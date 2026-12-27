{
  description = "leanpact: does your new JSON Schema still accept every old request?";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix = {
      url = "github:numtide/treefmt-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    leankeel = {
      url = "github:conao3/rust-leankeel";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs =
    inputs:
    inputs.flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [ inputs.treefmt-nix.flakeModule ];

      systems = [
        "x86_64-linux"
        "aarch64-darwin"
      ];

      perSystem =
        {
          pkgs,
          config,
          system,
          ...
        }:
        let
          python = pkgs.python3.withPackages (ps: [ ps.jsonschema ]);
          leanpact = pkgs.stdenv.mkDerivation {
            pname = "leanpact";
            inherit (builtins.fromTOML (builtins.readFile ./lakefile.toml)) version;
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./lakefile.toml
                ./lake-manifest.json
                ./lean-toolchain
                ./Leanpact.lean
                ./Leanpact
                ./Main.lean
                ./Tests.lean
                ./LICENSE
              ];
            };
            nativeBuildInputs = [ pkgs.lean4 ];
            buildPhase = ''
              export HOME=$TMPDIR
              lake build --wfail
              lake test
            '';
            installPhase = ''
              install -Dm755 .lake/build/bin/leanpact "$out/bin/leanpact"
              install -Dm644 LICENSE "$out/share/licenses/leanpact/LICENSE"
            '';
            meta = {
              description = "Check that a new JSON Schema accepts every instance the old one accepts";
              license = pkgs.lib.licenses.asl20;
              mainProgram = "leanpact";
            };
          };
          playgroundSrc = pkgs.lib.fileset.toSource {
            root = ./playground;
            fileset = pkgs.lib.fileset.unions [
              ./playground/server.py
              ./playground/index.html
              ./playground/lab.css
              ./playground/lab.js
            ];
          };
          playground = pkgs.writeShellApplication {
            name = "leanpact-playground";
            text = ''
              exec ${pkgs.python3}/bin/python3 -I ${playgroundSrc}/server.py \
                --bin ${leanpact}/bin/leanpact "$@"
            '';
          };
        in
        {
          packages.default = leanpact;
          packages.playground = playground;

          apps.default = {
            type = "app";
            program = "${leanpact}/bin/leanpact";
            meta.description = "Run the leanpact CLI";
          };
          apps.playground = {
            type = "app";
            program = "${playground}/bin/leanpact-playground";
            meta.description = "Run the local leanpact browser playground";
          };

          checks.default = leanpact;

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.wasm = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.emscripten
              pkgs.nodejs_24
              pkgs.python3
              pkgs.curl
            ];
            UV_INCLUDE = "${pkgs.libuv.dev}/include";
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.gnumake
              pkgs.nodejs_24
              pkgs.pnpm
              python
              (inputs.leankeel.packages.${system}.default.overrideAttrs { doCheck = false; })
              config.treefmt.build.wrapper
            ];
            # The type-aware linter ships a static build that also runs on NixOS.
            shellHook = pkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
              export TSRS_BINARY="$(git rev-parse --show-toplevel)/site/node_modules/.pnpm/node_modules/@tsrs/linux-x64-musl/tsrs"
            '';
          };
        };
    };
}
