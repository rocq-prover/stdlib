- in `ExtrOcamlZInt.v, ExtrOcamlNatInt.v`

  + the realizers of comparisons (`Pos.compare`, `N.compare`,
    `Z.compare`, `Nat.compare`, ...) are now monomorphic on OCaml `int`
    and `min`/`max` use `Stdlib.Int.min`/`Stdlib.Int.max`, avoiding
    calls to OCaml's slow polymorphic comparison in extracted code
    (`#336 <https://github.com/coq/stdlib/pull/336>`_,
    by Matthieu Sozeau).
