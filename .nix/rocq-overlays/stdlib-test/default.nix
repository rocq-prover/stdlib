{ rsync, rocq-core, stdlib, csdp, lib }:

lib.overrideRocqDerivation {

  pname = "stdlib-test";

  propagatedBuildInputs = [ rsync stdlib csdp ]
    ++ (with rocq-core.ocamlPackages; [ ocaml findlib zarith ]);

  buildPhase = ''
    cd test-suite
    make -j $NIX_BUILD_CORES PRINT_LOGS=1
  '';

  installPhase = ''
    echo "nothing to install"
  '';
} stdlib
