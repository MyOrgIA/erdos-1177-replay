import Lake
open Lake DSL

package «erdos-1177-replay» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`maxSynthPendingDepth, 3⟩
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "v4.33.0"

@[default_target]
lean_lib Erdos1177Replay where
  srcDir := "src"
  globs := #[.one `FC1177, .one `Erdos1177Bridge, .one `BridgeConversions,
             .one `BridgeChromatic, .one `BridgeUniform,
             .submodules `ErdosProblems, .submodules `FCVendored]
