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
          # The openqasm:aer backend runs the `python3` on PATH. Qiskit and
          # Qiskit Aer come from PyPI wheels in a project-local .venv that uv
          # builds from uv.lock, not from nixpkgs, whose qiskit-aer is marked
          # broken on Darwin.
          pythonTools = [
            pkgs.python3
            pkgs.uv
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
              checkInputs = testLibs ++ [ pkgs.python3 ];
              doCheck = true;
            };
            default = ohml;
          };

          devShells = {
            default = pkgs.mkShell {
              packages = [ pkgs.opam ] ++ devApps ++ pythonTools;
              nativeBuildInputs = buildApps;
              buildInputs = ocamlLibs ++ ppxLibs;
              checkInputs = testLibs;
              doCheck = true;
              # uv must build the venv on the shell's interpreter, never on one
              # it downloads.
              UV_PYTHON = "${pkgs.python3}/bin/python3";
              UV_PYTHON_DOWNLOADS = "never";
              shellHook = ''
                if [ -f uv.lock ]; then
                  uv sync --frozen --quiet
                  export VIRTUAL_ENV="$PWD/.venv"
                  export PATH="$VIRTUAL_ENV/bin:$PATH"
                fi
              '';
            };
          };
        };
    };
}
