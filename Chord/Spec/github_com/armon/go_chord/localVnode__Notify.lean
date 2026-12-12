/- Lean-first (no Rocq counterpart).

`localVnode.Notify`'s spec (RPC): `maybe_pred` (nil or `ok`) may become the predecessor; the
reply is a copy of the successors, each nil or `ok`; no error (the delegate is nil: `cfgOk`).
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
abbrev localVnode.Notify.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv mp : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv ∗ optVnodePtr ok mp }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"Notify")) (Val #mp))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); ⌜err = interface.nil⌝ ∗
      ∃ ps : List Loc, sl ↦* ps ∗ ⌜ps.length = 8⌝ ∗ [∗list] p ∈ ps, optVnodePtr ok p }}

end spec

end github_com.armon.go_chord

end Perennial
