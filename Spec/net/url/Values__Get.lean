/-
`v.Get(key)` (Go 1.27.3, `url.go`), of a key `v` does not have. Proved in `Proof/net/url/Values__Get.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.net.url.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace net.url

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : net.url.Assumptions]

/-- Of a key the map does not have: the empty string. -/
abbrev Values.Get.spec : Prop :=
  ∀ (mp : Loc) (dq : DFrac) (m : GMap GoString GoSlice) (key : GoString),
  (m !! key) = (none : Option GoSlice) →
  {{ (mp ↦${dq} m : IProp GF) }}
    (App (Val (mp @!! net.url.Values.ty @!! go!"Get")) (Val #key))
  {{ RET #(go!""); mp ↦${dq} m }}

end spec

end net.url
end Perennial
