/- Lean-first (no Rocq counterpart).

`LocalTransport.get`'s spec: under a read lock (borrowed from the reader pool with the thread's
token), the vnode registered under `vn`'s string, if any: a local vnode of the ring `r`.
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
abbrev LocalTransport.get.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t vn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isLocalTr ok r lt t ∗ vnodePtr ok vn ∗ threadTok }}
    (App (Val (lt @!! go.GoType.PointerType github_com.armon.go_chord.LocalTransport.ty @!!
      go!"get")) (Val #vn))
  {{ (obj : GoInterface) (b : Bool), RET (PairV #obj #b); threadTok ∗
      (⌜b = false⌝ ∨ ⌜b = true⌝ ∗ ∃ lv : Loc, ⌜obj = vnodeRPCVal lv⌝ ∗ vnLocal ok r lv) }}

end spec

end github_com.armon.go_chord

end Perennial
