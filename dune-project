(lang dune 3.17)
(name ocaml-tla)
(package
 (name ocaml-tla)
 (allow_empty)
 (synopsis "Check safety properties of pure OCaml modules with TLC")
 (depends
  (ocaml (and (>= 5.3.0) (< 5.4.0)))
  (dune (>= 3.17))
  (cmdliner (>= 2.0.0))
  (yojson (>= 3.0.0))))
