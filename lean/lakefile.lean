import Lake
open Lake DSL

package «pellegrini-p-constant» where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib «PellegriniPConstant» where
  srcDir := "."
