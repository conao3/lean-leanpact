{
  description = "SchemaFits: does your new JSON Schema still accept every old request?";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    treefmt-nix = {
      url = "github:numtide/treefmt-nix";
      inputs.nixpkgs.follows = "nixpkgs";
    };
    leankeel = {
      url = "github:conao3/rust-leankeel/a5815bf6a1432902444e14514e26b9421ea0a1f0";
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
          schemafits = pkgs.stdenv.mkDerivation {
            pname = "schemafits";
            inherit (builtins.fromTOML (builtins.readFile ./lakefile.toml)) version;
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.unions [
                ./lakefile.toml
                ./lake-manifest.json
                ./lean-toolchain
                ./SchemaFits.lean
                ./SchemaFits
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
              install -Dm755 .lake/build/bin/schemafits "$out/bin/schemafits"
              install -Dm644 LICENSE "$out/share/licenses/schemafits/LICENSE"
            '';
            meta = {
              description = "Check that a new JSON Schema accepts every instance the old one accepts";
              license = pkgs.lib.licenses.asl20;
              mainProgram = "schemafits";
            };
          };
        in
        {
          packages.default = schemafits;
          packages.playground = pkgs.writeShellApplication {
            name = "schemafits-playground";
            text = ''
              exec ${pkgs.python3}/bin/python3 -I ${./playground}/server.py \
                --bin ${schemafits}/bin/schemafits "$@"
            '';
          };

          apps.default = {
            type = "app";
            program = "${schemafits}/bin/schemafits";
            meta.description = "Run the schemafits CLI";
          };

          treefmt = {
            projectRootFile = "flake.nix";
            programs.nixfmt.enable = true;
          };

          devShells.default = pkgs.mkShell {
            packages = [
              pkgs.lean4
              pkgs.gnumake
              pkgs.nodejs_24
              pkgs.git
              python
              inputs.leankeel.packages.${system}.default
              config.treefmt.build.wrapper
            ];
          };
        };
    };
}
