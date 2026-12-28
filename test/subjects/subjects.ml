open Test_support

type t = {
  artifact : string;
  module_name : string option;
  policy : string option;
  native : Native.packed;
}

let example = Printf.sprintf "examples/.ocaml_tla_examples.objs/byte/%s.cmt"
let fixture = Printf.sprintf "test/fixtures/.test_fixtures.objs/byte/%s.cmt"

let bank ~init ~balance ~is_frozen ~withdraw ~freeze ~unfreeze property =
  {
    Native.init;
    actions = withdraw @ [ ("freeze", freeze); ("unfreeze", unfreeze) ];
    properties = [ property ];
    show =
      (fun s ->
        Printf.sprintf "{ balance = %d; frozen = %b }" (balance s) (is_frozen s));
  }

let buggy_bank property =
  let open Bank in
  bank ~init ~balance ~is_frozen ~freeze ~unfreeze property
    ~withdraw:
      [
        ("withdraw Ten", fun s -> withdraw s Ten);
        ("withdraw Twenty", fun s -> withdraw s Twenty);
        ("withdraw Fifty", fun s -> withdraw s Fifty);
      ]

let fixed_bank property =
  let open Bank_fixed in
  bank ~init ~balance ~is_frozen ~freeze ~unfreeze property
    ~withdraw:
      [
        ("withdraw Ten", fun s -> withdraw s Ten);
        ("withdraw Twenty", fun s -> withdraw s Twenty);
        ("withdraw Fifty", fun s -> withdraw s Fifty);
      ]

let semantics name native =
  {
    artifact = fixture "semantics";
    module_name = Some name;
    policy = None;
    native = Native.Subject (name, native);
  }

let property name = "Semantics." ^ name

let products =
  let open Semantics.Products in
  let color = function Red -> "Red" | Green -> "Green" in
  let colors = [ Red; Green ] and flags = [ false; true ] in
  let both make =
    List.concat_map (fun c -> List.map (fun on -> make c on) flags) colors
  in
  let cell { color = c; on } =
    Printf.sprintf "{ color = %s; on = %b }" (color c) on
  in
  let pair (flag, c) = Printf.sprintf "(%b, %s)" flag (color c) in
  {
    Native.init;
    actions =
      both (fun color on ->
          let c = { color; on } in
          ("paint " ^ cell c, fun s -> paint s c))
      @ both (fun c flag -> ("mix " ^ pair (flag, c), fun s -> mix s (flag, c)))
      @ [ ("turn", turn); ("wait ()", fun s -> wait s ()) ];
    properties = [ (property "Products.idle_forever", idle_forever) ];
    show =
      (fun s ->
        Printf.sprintf "{ cell = %s; pair = %s; idle = () }" (cell s.cell)
          (pair s.pair));
  }

let all =
  let counter artifact native =
    { artifact; module_name = None; policy = None; native }
  in
  [
    counter (example "counter")
      (Subject
         ( "counter",
           Counter.
             {
               init;
               actions = [ ("increment", increment) ];
               properties = [ ("Counter.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    counter (fixture "counter_fixed")
      (Subject
         ( "fixed counter",
           Counter_fixed.
             {
               init;
               actions = [ ("increment", increment) ];
               properties = [ ("Counter_fixed.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    counter (fixture "counter_five")
      (Subject
         ( "counter to five",
           Counter_five.
             {
               init;
               actions = [ ("increment", increment) ];
               properties = [ ("Counter_five.small", small) ];
               show = (fun s -> Printf.sprintf "{ count = %d }" s.count);
             } ));
    {
      artifact = example "wallet";
      module_name = Some "Wallet";
      policy = None;
      native =
        Subject
          ( "wallet",
            Wallet.Wallet.
              {
                init;
                actions =
                  List.map
                    (fun n ->
                      (Printf.sprintf "withdraw %d" n, fun s -> withdraw s n))
                    [ 10; 20; 50 ];
                properties = [ ("Wallet.Wallet.non_negative", non_negative) ];
                show = (fun s -> Printf.sprintf "{ balance = %d }" s.balance);
              } );
    };
    {
      artifact = example "bank_tla";
      module_name = None;
      policy = None;
      native =
        Subject
          ( "bank sidecar",
            buggy_bank
              ("Bank_tla.Model.non_negative", Bank_tla.Model.non_negative) );
    };
    {
      artifact = example "bank";
      module_name = None;
      policy = Some "Bank_policy.non_negative";
      native =
        Subject
          ( "bank policy",
            buggy_bank ("Bank_policy.non_negative", Bank_policy.non_negative) );
    };
    {
      artifact = fixture "bank_fixed_tla";
      module_name = None;
      policy = None;
      native =
        Subject
          ( "fixed bank sidecar",
            fixed_bank
              ( "Bank_fixed_tla.Model.non_negative",
                Bank_fixed_tla.Model.non_negative ) );
    };
    {
      artifact = fixture "bank_fixed";
      module_name = None;
      policy = Some "Bank_fixed_policy.non_negative";
      native =
        Subject
          ( "fixed bank policy",
            fixed_bank
              ("Bank_fixed_policy.non_negative", Bank_fixed_policy.non_negative)
          );
    };
    semantics "Swap"
      Semantics.Swap.
        {
          init;
          actions = [ ("swap", swap); ("rebuild", rebuild) ];
          properties = [ (property "Swap.sum", sum) ];
          show =
            (fun s -> Printf.sprintf "{ left = %d; right = %d }" s.left s.right);
        };
    semantics "Shadow"
      Semantics.Shadow.
        {
          init;
          actions = [ ("step", step) ];
          properties = [ (property "Shadow.small", small) ];
          show = string_of_int;
        };
    semantics "Operators"
      Semantics.Operators.
        {
          init;
          actions = [ ("decrease", decrease) ];
          properties = [ (property "Operators.bounded", bounded) ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Products" products;
    semantics "Lazy_branches"
      Semantics.Lazy_branches.
        {
          init;
          actions = [ ("skip", skip) ];
          properties = [ (property "Lazy_branches.fits", fits) ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Quiet"
      Semantics.Quiet.
        {
          init;
          actions = [ ("noop", noop); ("same", same) ];
          properties = [ (property "Quiet.always", always) ];
          show = string_of_bool;
        };
    semantics "Guarded"
      Semantics.Guarded.
        {
          init;
          actions = [ ("push", push) ];
          properties = [];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Safe_assert"
      Semantics.Safe_assert.
        {
          init;
          actions = [ ("flip", flip); ("check", check) ];
          properties = [];
          show = (function On -> "On" | Off -> "Off");
        };
    semantics "False_start"
      Semantics.False_start.
        {
          init;
          actions = [ ("keep", keep) ];
          properties =
            [
              (property "False_start.fine", fine);
              (property "False_start.zero", zero);
            ];
          show = (fun s -> Printf.sprintf "{ n = %d }" s.n);
        };
    semantics "Polymorphic_helper"
      Semantics.Polymorphic_helper.
        {
          init;
          actions = [ ("next", next) ];
          properties = [ (property "Polymorphic_helper.small", small) ];
          show = (fun s -> Printf.sprintf "{ a = %d; b = %b }" s.a s.b);
        };
  ]
  @ List.map
      (fun (Native.Subject (name, _) as native) ->
        {
          artifact = "test/generated/.generated.objs/byte/generated_models.cmt";
          module_name = Some name;
          policy = None;
          native;
        })
      Generated_harness.subjects
