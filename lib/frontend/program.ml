type world = {
  store : Unit_store.t;
  indexes : (string, t) Hashtbl.t;
  opaque : string list;
  exceptions : (string, string) Hashtbl.t;
  mutable met : string list;
}

and t = {
  world : world;
  unit : Compiled_unit.t;
  values : (string, value_entry) Hashtbl.t;
  types : (string, type_entry) Hashtbl.t;
  modules : (string, module_) Hashtbl.t;
  constructors : (string, exception_entry) Hashtbl.t;
  applications : (Location.t, module_) Hashtbl.t;
  module_types : (string, Types.module_type) Hashtbl.t;
}

and binding = {
  owner : t;
  key : string;
  qualified : string;
  definition : Typedtree.value_binding;
}

and value_entry =
  | Defined of binding
  | Value_of_module of module_ * string
  | No_body of string

and scope = { home : t; signatures : (Types.signature * module_) list }

and declared_type = {
  type_key : string;
  type_name : string;
  declaration : Types.type_declaration;
  declared_in : scope;
}

and type_entry =
  | Type_here of declared_type
  | Type_of_module of module_ * string

and exception_entry =
  | Made_here of {
      exception_key : string;
      written : string;
      labels : Types.label_declaration list option;
    }
  | Same_as of Path.t
  | Exception_of_module of module_ * string

and module_ =
  | Unit of t
  | Structure of { inside : t; path : string; structure : Typedtree.structure }
  | Reference of scope * Path.t
  | Constrained of { body : module_; seen_as : Types.module_type; from : scope }
  | Applied of {
      made : collection_name;
      functor_ : module_;
      argument : module_;
    }
  | Collection of collection
  | Standard_library of string
  | Absent of { seen_from : world; unit_name : string; path : string }
  | Opaque of string

and collection_name = { application : string; label : string }

and collection = {
  made : collection_name;
  shape : shape;
  keys : Ocaml_tla_core.Ty.keys;
}

and shape = Sets | Maps

type exception_ = {
  exception_name : string;
  inline : (Types.label_declaration list * scope) option;
}

type hidden = {
  hidden_key : string;
  hidden_name : string;
  hidden_unit : string;
}

type value =
  | Binding of binding
  | Standard of string
  | Foreign of { unit_name : string; reason : string }
  | Unresolved of string

type type_target =
  | Declared of declared_type
  | Hidden of hidden
  | Predefined of string
  | Collected of collection
  | Unknown_type of string

type view = {
  label : string;
  signature : Types.signature;
  scope : scope;
  self : module_;
}

let unit_of t = t.unit
let inside home = { home; signatures = [] }
let scope_unit scope = scope.home.unit
let opaque_declared scope = scope.home.world.opaque

let world store ~opaque =
  {
    store;
    indexes = Hashtbl.create 16;
    opaque;
    exceptions = Hashtbl.create 8;
    met = [];
  }

let opaque_met world = world.met

let index world (unit : Compiled_unit.t) =
  let build () =
    let t =
      {
        world;
        unit;
        values = Hashtbl.create 64;
        types = Hashtbl.create 16;
        modules = Hashtbl.create 16;
        constructors = Hashtbl.create 4;
        applications = Hashtbl.create 4;
        module_types = Hashtbl.create 4;
      }
    in
    let key id = unit.name ^ "#" ^ Ident.unique_name id in
    let rec module_expression path (expression : Typedtree.module_expr) =
      match expression.mod_desc with
      | Tmod_ident (target, _) -> Reference (inside t, target)
      | Tmod_structure structure ->
          visit path structure;
          Structure { inside = t; path; structure }
      | Tmod_constraint (inner, seen_as, _, _) ->
          Constrained
            { body = module_expression path inner; seen_as; from = inside t }
      | Tmod_functor _ -> Opaque "a functor"
      | Tmod_apply (functor_, argument, _) ->
          let made =
            {
              application =
                Printf.sprintf "%s#%s@%d" unit.name path
                  expression.mod_loc.loc_start.pos_cnum;
              label = path;
            }
          in
          let applied =
            Applied
              {
                made;
                functor_ = module_expression path functor_;
                argument = module_expression path argument;
              }
          in
          Hashtbl.replace t.applications expression.mod_loc applied;
          applied
      | Tmod_apply_unit _ -> Opaque "a functor application"
      | Tmod_unpack _ -> Opaque "a first-class module"
    and import module_ (signature : Types.signature) =
      List.iter
        (fun (item : Types.signature_item) ->
          match item with
          | Sig_value (id, _, _) ->
              Hashtbl.replace t.values (Ident.unique_name id)
                (Value_of_module (module_, Ident.name id))
          | Sig_type (id, _, _, _) ->
              Hashtbl.replace t.types (Ident.unique_name id)
                (Type_of_module (module_, Ident.name id))
          | Sig_module (id, _, _, _, _) ->
              Hashtbl.replace t.modules (Ident.unique_name id)
                (Opaque "a module introduced by include; name its original path")
          | Sig_modtype (id, declaration, _) ->
              Option.iter
                (Hashtbl.replace t.module_types (Ident.unique_name id))
                declaration.mtd_type
          | Sig_typext (id, _, _, _) ->
              Hashtbl.replace t.constructors (Ident.unique_name id)
                (Exception_of_module (module_, Ident.name id))
          | Sig_class _ | Sig_class_type _ -> ())
        signature
    and visit path (structure : Typedtree.structure) =
      let qualify name = path ^ "." ^ name in
      let define (definition : Typedtree.value_binding) =
        match Pattern_name.of_pattern definition.vb_pat with
        | Some id ->
            Hashtbl.replace t.values (Ident.unique_name id)
              (Defined
                 {
                   owner = t;
                   key = key id;
                   qualified = qualify (Ident.name id);
                   definition;
                 })
        | None ->
            List.iter
              (fun id ->
                Hashtbl.replace t.values (Ident.unique_name id)
                  (No_body "bound by a destructuring top-level pattern"))
              (Typedtree.pat_bound_idents definition.vb_pat)
      in
      let define_type (declaration : Typedtree.type_declaration) =
        Hashtbl.replace t.types
          (Ident.unique_name declaration.typ_id)
          (Type_here
             {
               type_key = key declaration.typ_id;
               type_name = qualify declaration.typ_name.txt;
               declaration = declaration.typ_type;
               declared_in = inside t;
             })
      in
      let define_constructor (made : Typedtree.extension_constructor) =
        Hashtbl.replace t.constructors
          (Ident.unique_name made.ext_id)
          (match made.ext_kind with
          | Text_decl _ ->
              Made_here
                {
                  exception_key = key made.ext_id;
                  written = qualify made.ext_name.txt;
                  labels =
                    (match made.ext_type.ext_args with
                    | Cstr_record labels -> Some labels
                    | Cstr_tuple _ -> None);
                }
          | Text_rebind (path, _) -> Same_as path)
      in
      let define_module (binding : Typedtree.module_binding) =
        Option.iter
          (fun id ->
            Hashtbl.replace t.modules (Ident.unique_name id)
              (module_expression (qualify (Ident.name id)) binding.mb_expr))
          binding.mb_id
      in
      List.iter
        (fun (item : Typedtree.structure_item) ->
          match item.str_desc with
          | Tstr_value (_, bindings) -> List.iter define bindings
          | Tstr_type (_, declarations) -> List.iter define_type declarations
          | Tstr_module binding -> define_module binding
          | Tstr_recmodule bindings -> List.iter define_module bindings
          | Tstr_modtype { mtd_id; mtd_type; _ } ->
              Option.iter
                (fun (declared : Typedtree.module_type) ->
                  Hashtbl.replace t.module_types (Ident.unique_name mtd_id)
                    declared.mty_type)
                mtd_type
          | Tstr_include { incl_mod; incl_type; _ } ->
              import (module_expression path incl_mod) incl_type
          | Tstr_open { open_expr; open_bound_items; _ } ->
              if open_bound_items <> [] then
                import (module_expression path open_expr) open_bound_items
          | Tstr_primitive { val_id; _ } ->
              Hashtbl.replace t.values (Ident.unique_name val_id)
                (No_body "an external primitive")
          | Tstr_exception { tyexn_constructor; _ } ->
              define_constructor tyexn_constructor
          | Tstr_typext { tyext_constructors; _ } ->
              List.iter define_constructor tyext_constructors
          | Tstr_eval _ | Tstr_class _ | Tstr_class_type _ | Tstr_attribute _ ->
              ())
        structure.str_items
    in
    visit unit.display_name unit.structure;
    Hashtbl.replace world.indexes unit.name t;
    t
  in
  match Hashtbl.find_opt world.indexes unit.name with
  | Some t -> t
  | None -> build ()

let last_named name project signature =
  List.fold_left
    (fun found item ->
      match project item with
      | Some (id, contents) when String.equal (Ident.name id) name ->
          Some (id, contents)
      | Some _ | None -> found)
    None signature

let type_item : Types.signature_item -> _ = function
  | Sig_type (id, declaration, _, _) -> Some (id, declaration)
  | _ -> None

let module_item : Types.signature_item -> _ = function
  | Sig_module (id, _, declaration, _, _) -> Some (id, declaration.md_type)
  | _ -> None

let module_type_item : Types.signature_item -> _ = function
  | Sig_modtype (id, declaration, _) -> Some (id, declaration.mtd_type)
  | _ -> None

let owner_of scope project id =
  List.find_map
    (fun (signature, module_) ->
      if
        List.exists
          (fun item ->
            Option.fold ~none:false
              ~some:(fun (other, _) -> Ident.same id other)
              (project item))
          signature
      then Some module_
      else None)
    scope.signatures

let standard_module name =
  let without prefix =
    if String.starts_with ~prefix name then
      let skipped = String.length prefix in
      Some (String.sub name skipped (String.length name - skipped))
    else None
  in
  Option.value ~default:name (List.find_map without [ "Stdlib__"; "Stdlib." ])

let missing = function
  | Opaque reason -> reason
  | Absent { unit_name; _ } ->
      "no implementation artifact for unit " ^ unit_name
  | Standard_library name -> name ^ " is outside the supported subset"
  | Unit _ | Structure _ | Constrained _ | Reference _ | Applied _
  | Collection _ ->
      "unresolved module"

let taken_as_opaque world name =
  let taken = List.mem name world.opaque in
  if taken && not (List.mem name world.met) then world.met <- name :: world.met;
  if taken then `Taken else `Seen

let rec resolve_module scope (path : Path.t) =
  let from_unit name =
    if
      String.equal name "Stdlib"
      || String.starts_with ~prefix:"Stdlib__" name
      || String.starts_with ~prefix:"Camlinternal" name
    then Standard_library name
    else
      let world = scope.home.world in
      match Unit_store.find world.store ~from:(Some scope.home.unit) name with
      | Some unit -> Unit (index world unit)
      | None ->
          let path = Str.global_replace (Str.regexp_string "__") "." name in
          Absent { seen_from = world; unit_name = name; path }
  in
  match path with
  | Pident id when Ident.persistent id -> from_unit (Ident.name id)
  | Pident id -> (
      match owner_of scope module_item id with
      | Some module_ -> member_module module_ (Ident.name id)
      | None ->
          follow
            (Option.value
               ~default:(Opaque ("unknown module " ^ Ident.name id))
               (Hashtbl.find_opt scope.home.modules (Ident.unique_name id))))
  | Pdot (parent, name) -> member_module (resolve_module scope parent) name
  | Papply _ | Pextra_ty _ -> Opaque "a functor application"

and follow = function
  | Reference (scope, path) -> resolve_module scope path
  | Applied { made; functor_; argument } -> (
      let unsupported = Opaque "a functor application" in
      let collection shape =
        let plain = [ "compare"; "String.compare"; "Int.compare" ] in
        let rec order = function
          | Standard name when List.mem name plain -> `Plain
          | Binding { owner; definition; _ } -> (
              match definition.vb_expr.exp_desc with
              | Texp_ident (path, _, _) -> order (value (inside owner) path)
              | _ -> `Other)
          | Standard _ | Foreign _ | Unresolved _ -> `Other
        in
        let applied keys = Collection { made; shape; keys } in
        match
          (member_type argument "t", order (member_value argument "compare"))
        with
        | Predefined "int", `Plain -> applied Integer_keys
        | Predefined "string", `Plain -> applied String_keys
        | _ ->
            Opaque
              "a map or set whose keys are not int or string in their usual \
               order"
      in
      match body functor_ with
      | Error (Standard_library name) -> (
          match standard_module name with
          | "Map.Make" -> collection Maps
          | "Set.Make" -> collection Sets
          | other -> Opaque ("the functor application " ^ other))
      | _ -> unsupported)
  | ( Unit _ | Structure _ | Constrained _ | Standard_library _ | Absent _
    | Opaque _ | Collection _ ) as module_ ->
      module_

and member_module module_ name =
  match body module_ with
  | Error module_ -> (
      match module_ with
      | Standard_library parent -> Standard_library (parent ^ "." ^ name)
      | Absent { seen_from; unit_name; path } ->
          Absent { seen_from; unit_name; path = path ^ "." ^ name }
      | module_ -> module_)
  | Ok (home, structure) ->
      Option.fold
        ~none:(Opaque ("no module named " ^ name))
        ~some:(fun (id, _) -> resolve_module (inside home) (Pident id))
        (last_named name module_item structure.Typedtree.str_type)

and body module_ =
  match follow module_ with
  | Unit t -> Ok (t, t.unit.structure)
  | Structure { inside; structure; _ } -> Ok (inside, structure)
  | Constrained { body = inner; _ } -> body inner
  | ( Standard_library _ | Absent _ | Opaque _ | Reference _ | Applied _
    | Collection _ ) as other ->
      Error other

and value_entry t id =
  match Hashtbl.find_opt t.values (Ident.unique_name id) with
  | Some (Defined binding) -> Binding binding
  | Some (Value_of_module (module_, name)) -> member_value module_ name
  | Some (No_body reason) -> Unresolved reason
  | None -> Unresolved (Ident.name id ^ " has no visible definition")

and member_value module_ name =
  let value_item : Types.signature_item -> _ = function
    | Sig_value (id, description, _) -> Some (id, description)
    | _ -> None
  in
  match body module_ with
  | Error (Standard_library "Stdlib") -> Standard name
  | Error (Standard_library parent) ->
      Standard (standard_module parent ^ "." ^ name)
  | Error (Collection { shape; _ }) ->
      Standard
        ((match shape with Maps -> "Map.Make." | Sets -> "Set.Make.") ^ name)
  | Error (Absent { unit_name; _ } as absent) ->
      Foreign { unit_name; reason = missing absent }
  | Error other -> Unresolved (missing other)
  | Ok (home, structure) ->
      Option.fold
        ~none:(Unresolved ("no value named " ^ name))
        ~some:(fun (id, _) -> value_entry home id)
        (last_named name value_item structure.str_type)

and value scope (path : Path.t) =
  match path with
  | Pident id -> value_entry scope.home id
  | Pdot (parent, name) -> member_value (resolve_module scope parent) name
  | Papply _ | Pextra_ty _ -> Unresolved "a functor application"

and type_entry t id =
  match Hashtbl.find_opt t.types (Ident.unique_name id) with
  | Some (Type_here declared) -> canonical declared
  | Some (Type_of_module (module_, name)) -> member_type module_ name
  | None -> Unknown_type ("unknown type " ^ Ident.name id)

and canonical declared =
  let world = declared.declared_in.home.world in
  match taken_as_opaque world declared.type_name with
  | `Taken ->
      Hidden
        {
          hidden_key = declared.type_key;
          hidden_name = declared.type_name;
          hidden_unit = declared.declared_in.home.unit.name;
        }
  | `Seen -> (
      match Option.map Types.get_desc declared.declaration.type_manifest with
      | Some (Tconstr (path, [], _))
        when declared.declaration.type_arity = 0
             && declared.declaration.type_private = Public ->
          type_ declared.declared_in path
      | Some _ | None -> Declared declared)

and member_type module_ name =
  match body module_ with
  | Error (Standard_library parent) -> (
      match (standard_module parent, name) with
      | ( (("Bool" | "Float" | "Int" | "List" | "Option" | "String" | "Unit") as
           owner),
          "t" ) ->
          Predefined (String.lowercase_ascii owner)
      | "Stdlib", "result" | "Result", "t" -> Predefined "result"
      | _ ->
          Unknown_type (parent ^ "." ^ name ^ " is outside the supported subset")
      )
  | Error (Collection ({ shape; keys; _ } as collection)) -> (
      match (name, shape) with
      | "t", _ -> Collected collection
      | "key", Maps | "elt", Sets ->
          Predefined
            (Ocaml_tla_core.Ty.to_string (Ocaml_tla_core.Ty.key_type keys))
      | _ -> Unknown_type ("no type named " ^ name))
  | Error (Absent { seen_from; unit_name; path } as absent) -> (
      let hidden_name = path ^ "." ^ name in
      match taken_as_opaque seen_from hidden_name with
      | `Taken ->
          Hidden
            { hidden_key = hidden_name; hidden_name; hidden_unit = unit_name }
      | `Seen -> Unknown_type (missing absent))
  | Error other -> Unknown_type (missing other)
  | Ok (home, structure) ->
      Option.fold
        ~none:(Unknown_type ("no type named " ^ name))
        ~some:(fun (id, _) -> type_entry home id)
        (last_named name type_item structure.str_type)

and type_ scope (path : Path.t) =
  match path with
  | Pident id when Ident.is_predef id -> Predefined (Ident.name id)
  | Pident id ->
      Option.fold
        ~none:(fun () -> type_entry scope.home id)
        ~some:(fun module_ () -> member_type module_ (Ident.name id))
        (owner_of scope type_item id)
        ()
  | Pdot (parent, name) -> member_type (resolve_module scope parent) name
  | Papply _ -> Unknown_type "a functor application"
  | Pextra_ty _ -> Unknown_type "an inline record"

let rec exception_ scope (path : Path.t) =
  let plain exception_name = { exception_name; inline = None } in
  let distinct key written =
    let names = scope.home.world.exceptions in
    let rec pick n =
      let name = if n = 1 then written else Printf.sprintf "%s/%d" written n in
      match Hashtbl.find_opt names name with
      | Some other when not (String.equal other key) -> pick (n + 1)
      | Some _ | None ->
          Hashtbl.replace names name key;
          name
    in
    pick 1
  in
  let rec entry home id =
    match Hashtbl.find_opt home.constructors (Ident.unique_name id) with
    | Some (Made_here { exception_key; written; labels }) ->
        Ok
          {
            exception_name = distinct exception_key written;
            inline = Option.map (fun labels -> (labels, inside home)) labels;
          }
    | Some (Same_as path) -> exception_ (inside home) path
    | Some (Exception_of_module (module_, name)) -> member module_ name
    | None -> Error (Ident.name id ^ " has no visible definition")
  and member module_ name =
    let constructor_item : Types.signature_item -> _ = function
      | Sig_typext (id, constructor, _, _) -> Some (id, constructor)
      | _ -> None
    in
    match body module_ with
    | Error (Standard_library "Stdlib") -> Ok (plain name)
    | Error (Standard_library parent) ->
        Ok (plain (standard_module parent ^ "." ^ name))
    | Error other -> Error (missing other)
    | Ok (home, structure) ->
        Option.fold
          ~none:(Error ("no exception named " ^ name))
          ~some:(fun (id, _) -> entry home id)
          (last_named name constructor_item structure.str_type)
  in
  match path with
  | Pident id when Ident.is_predef id -> Ok (plain (Ident.name id))
  | Pident id -> entry scope.home id
  | Pdot (parent, name) -> member (resolve_module scope parent) name
  | Papply _ | Pextra_ty _ -> Error "a functor application"

let exported_value view name = member_value view.self name

let rec signature_of scope (module_type : Types.module_type) =
  match module_type with
  | Mty_signature signature -> Some (signature, scope)
  | Mty_ident (Pident id) ->
      let declared =
        match
          List.find_map
            (fun (signature, _) ->
              last_named (Ident.name id) module_type_item signature)
            scope.signatures
        with
        | Some (other, declared) when Ident.same other id -> declared
        | Some _ | None ->
            Hashtbl.find_opt scope.home.module_types (Ident.unique_name id)
      in
      Option.bind declared (signature_of scope)
  | Mty_ident (Pdot (parent, name)) ->
      Option.bind
        (Result.to_option (body (resolve_module scope parent)))
        (fun (home, (structure : Typedtree.structure)) ->
          Option.bind
            (Option.bind
               (last_named name module_type_item structure.str_type)
               snd)
            (signature_of (inside home)))
  | Mty_ident (Papply _ | Pextra_ty _) | Mty_functor _ | Mty_alias _ -> None

let narrowed ~label self scope module_type =
  Option.map
    (fun (signature, scope) ->
      let signatures = (signature, self) :: scope.signatures in
      { label; signature; scope = { scope with signatures }; self })
    (signature_of scope module_type)

let unit_view t =
  let self = Unit t in
  {
    label = t.unit.display_name;
    signature = t.unit.public;
    scope = { home = t; signatures = [ (t.unit.public, self) ] };
    self;
  }

let view_of label module_ =
  match follow module_ with
  | Unit t -> Some { (unit_view t) with label }
  | Structure { inside = home; structure; _ } as self ->
      Some { label; signature = structure.str_type; scope = inside home; self }
  | Constrained { seen_as; from; _ } as self ->
      narrowed ~label self from seen_as
  | Reference _ | Applied _ | Collection _ | Standard_library _ | Absent _
  | Opaque _ ->
      None

let submodule view name =
  let label = view.label ^ "." ^ name in
  let own () = view_of label (member_module view.self name) in
  match last_named name module_item view.signature with
  | Some (_, Mty_alias path) -> view_of label (resolve_module view.scope path)
  | Some (_, module_type) -> (
      match view.self with
      | Unit _ | Constrained _ ->
          narrowed ~label (member_module view.self name) view.scope module_type
      | Structure _ | Reference _ | Applied _ | Collection _
      | Standard_library _ | Absent _ | Opaque _ ->
          own ())
  | None -> own ()

let rec hidden_identity scope (path : Path.t) =
  let rec module_name module_ =
    match module_ with
    | Unit t -> t.unit.name
    | Structure { inside; path; _ } -> inside.unit.name ^ "/" ^ path
    | Constrained { body; _ } -> module_name body
    | Reference _ | Applied _ | Collection _ | Standard_library _ | Absent _
    | Opaque _ ->
        ""
  in
  let declared_as from module_ name (declaration : Types.type_declaration) =
    match (declaration.type_kind, declaration.type_manifest) with
    | Type_abstract _, None -> Some (module_name module_ ^ "." ^ name)
    | _, Some manifest -> (
        match Types.get_desc manifest with
        | Tconstr (path, _, _) -> hidden_identity from path
        | _ -> None)
    | _, None -> None
  in
  let member module_ name =
    Option.bind (view_of "" module_) (fun view ->
        Option.bind (last_named name type_item view.signature)
          (fun (_, declaration) ->
            declared_as view.scope view.self name declaration))
  in
  match path with
  | Pident id when Ident.is_predef id -> None
  | Pident id -> (
      let from_signature =
        List.find_map
          (fun (signature, module_) ->
            match last_named (Ident.name id) type_item signature with
            | Some (other, declaration) when Ident.same id other ->
                Some (module_, declaration)
            | Some _ | None -> None)
          scope.signatures
      in
      match
        ( from_signature,
          Hashtbl.find_opt scope.home.types (Ident.unique_name id) )
      with
      | Some (module_, declaration), _ ->
          declared_as scope module_ (Ident.name id) declaration
      | None, Some (Type_of_module (module_, name)) ->
          member (follow module_) name
      | None, Some (Type_here { declaration; declared_in; _ }) ->
          Option.bind declaration.type_manifest (fun manifest ->
              match Types.get_desc manifest with
              | Tconstr (path, _, _) -> hidden_identity declared_in path
              | _ -> None)
      | None, None -> None)
  | Pdot (parent, name) -> member (resolve_module scope parent) name
  | Papply _ | Pextra_ty _ -> None

let exported_identity view name =
  Option.bind (last_named name type_item view.signature) (fun (id, _) ->
      hidden_identity view.scope (Pident id))

let application t (expression : Typedtree.module_expr) =
  match
    Option.map follow (Hashtbl.find_opt t.applications expression.mod_loc)
  with
  | Some (Collection collection) -> Ok collection
  | Some other -> Error (missing other)
  | None -> Error "a functor application"

let marked_modules t =
  let rec visit path (structure : Typedtree.structure) =
    List.concat_map
      (fun (item : Typedtree.structure_item) ->
        match item.str_desc with
        | Tstr_module binding -> visit_binding path binding
        | Tstr_recmodule bindings ->
            List.concat_map (visit_binding path) bindings
        | _ -> [])
      structure.str_items
  and visit_binding path (binding : Typedtree.module_binding) =
    let path = path @ Option.to_list binding.mb_name.txt in
    let here =
      match Annotation.model binding.mb_attributes with
      | Marked -> [ path ]
      | Unmarked -> []
    in
    let rec nested (expression : Typedtree.module_expr) =
      match expression.mod_desc with
      | Tmod_structure structure -> visit path structure
      | Tmod_constraint (inner, _, _, _) -> nested inner
      | _ -> []
    in
    here @ nested binding.mb_expr
  in
  visit [] t.unit.structure

let rec implementation_items module_ select =
  let included_modules home (structure : Typedtree.structure) =
    List.filter_map
      (fun (item : Typedtree.structure_item) ->
        match item.str_desc with
        | Tstr_include { incl_mod; _ } ->
            let rec target (expression : Typedtree.module_expr) =
              match expression.mod_desc with
              | Tmod_ident (target, _) ->
                  Some (resolve_module (inside home) target)
              | Tmod_structure structure ->
                  Some (Structure { inside = home; path = ""; structure })
              | Tmod_constraint (inner, _, _, _) -> target inner
              | Tmod_functor _ | Tmod_apply _ | Tmod_apply_unit _
              | Tmod_unpack _ ->
                  None
            in
            target incl_mod
        | _ -> None)
      structure.str_items
  in
  match body module_ with
  | Error _ -> []
  | Ok (home, structure) ->
      List.concat_map (select home) structure.str_items
      @ List.concat_map
          (fun included -> implementation_items included select)
          (included_modules home structure)

let implementation_bindings view =
  let add kept binding =
    if List.exists (fun other -> String.equal other.key binding.key) kept then
      kept
    else kept @ [ binding ]
  in
  List.fold_left add []
    (implementation_items view.self (fun home item ->
         match item.str_desc with
         | Tstr_value (_, bindings) ->
             List.filter_map
               (fun (binding : Typedtree.value_binding) ->
                 Option.bind (Pattern_name.of_pattern binding.vb_pat) (fun id ->
                     match value_entry home id with
                     | Binding binding -> Some binding
                     | Standard _ | Foreign _ | Unresolved _ -> None))
               bindings
         | _ -> []))

let marked_types view =
  List.sort_uniq String.compare
    (implementation_items view.self (fun _ item ->
         match item.str_desc with
         | Tstr_type (_, declarations) ->
             List.filter_map
               (fun (declaration : Typedtree.type_declaration) ->
                 match Annotation.state declaration.typ_attributes with
                 | Marked -> Some declaration.typ_name.txt
                 | Unmarked -> None)
               declarations
         | _ -> []))

let implementation_type view name = member_type view.self name
