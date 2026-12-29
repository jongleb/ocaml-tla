(lang dune 3.17)
(name ocaml-tla)
(generate_opam_files true)
(source (github jongleb/ocaml-tla))
(maintainers jongleb)
(authors jongleb)
(license MIT)

(package
 (name ocaml-tla)
 (allow_empty)
 (synopsis "Check safety properties of pure OCaml modules with TLC")
 (depends
  (ocaml (and (>= 5.3.0) (< 5.6.0)))
  (dune (>= 3.17))
  (cmdliner (>= 2.0.0))
  (yojson (>= 3.0.0))))
