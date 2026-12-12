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
          pythonPackages =
            with pkgs;
            [
              poetry
              python3
            ]
            ++ pkgs.lib.optionals stdenv.isLinux (
              with pkgs.python3Packages;
              [
                numpy
              ]
            );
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
