/- Lean-first (no Rocq counterpart).

`TCPTransport.lookup`'s spec: `get`, false for nil.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev TCPTransport.lookup.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ ⌜okSmall ok⌝ ∗ isTCPIn ok t ∗ optVnodePtr ok vn ∗ threadTok }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"lookup")) (Val #vn))
  {{ (obj : GoInterface) (b : Bool), RET (PairV #obj #b); threadTok ∗
      (⌜b = false⌝ ∨ ⌜b = true⌝ ∗ ∃ lv : Loc, ⌜obj = vnodeRPCVal lv⌝ ∗ isVnodeCore ok lv) }}

end spec

end github_com.armon.go_chord

end Perennial
