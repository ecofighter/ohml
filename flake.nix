{
  inputs = {
    nixpkgs.url = "github:nixos/nixpkgs/nixos-26.05";
    flake-parts.url = "github:hercules-ci/flake-parts";
  };
  outputs =
    inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];

      perSystem =
        { pkgs, ... }:
        let
          ocamlPackages = pkgs.ocamlPackages;
          buildApps = with ocamlPackages; [
            ocaml
            findlib
            menhir
            dune_3
          ];
          ppxLibs = with ocamlPackages; [
            ppx_base
          ];
          ocamlLibs = with ocamlPackages; [
            base
            stdio
            logs
            xdg
            linenoise
            cmdliner
            menhirLib
            lacaml
          ];
          testLibs = with ocamlPackages; [
            alcotest
            qcheck
            qcheck-alcotest
          ];
          devApps = with ocamlPackages; [
            merlin
            ocaml-lsp
            utop
            ocamlformat
            odoc
          ];
          # nixpkgs marks qiskit-aer broken on Darwin: its build does not find
          # omp.h there. With OpenMP among the build inputs it builds and its
          # tests pass.
          qiskitAer =
            ps:
            if pkgs.stdenv.isDarwin then
              ps.qiskit-aer.overridePythonAttrs (old: {
                buildInputs = (old.buildInputs or [ ]) ++ [ pkgs.llvmPackages.openmp ];
                meta = old.meta // {
                  broken = false;
                };
              })
            else
              ps.qiskit-aer;
          # What the openqasm:aer backend imports from the `python3` on PATH.
          pythonPackages = [
            (pkgs.python3.withPackages (ps: [
              ps.qiskit
              (qiskitAer ps)
            ]))
          ];
        in
        {
          packages = rec {
            ohml = ocamlPackages.buildDunePackage {
              pname = "ohml";
              version = "0.0.1-dev";
              src = ./.;

              nativeBuildInputs = buildApps;
              buildInputs = ocamlLibs ++ ppxLibs;
              checkInputs = testLibs ++ pythonPackages;
              doCheck = true;
            };
            default = ohml;
          };

          devShells = {
            default = pkgs.mkShell {
              packages = [ pkgs.opam ] ++ devApps;
              nativeBuildInputs = buildApps;
              buildInputs = ocamlLibs ++ ppxLibs;
              checkInputs = testLibs ++ pythonPackages;
              doCheck = true;
            };
          };
        };
    };
}
