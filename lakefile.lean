import Lake
open Lake DSL

package «lqg-metric-kpz» where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require «lean-formalizations» from git
  "https://github.com/leobon12/lean-formalizations.git" @ "d9e0f7d6fdb53cffae901e4744693e82cc24f204"

@[default_target]
lean_lib LQGMetricKPZ where
  globs := #[.submodules `LQGMetricKPZ]
