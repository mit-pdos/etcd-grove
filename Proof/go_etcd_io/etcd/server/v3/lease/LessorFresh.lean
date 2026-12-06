/-
**A member's fresh lessor name, sealed** (the one-spec plan's M1, `notes/etcd-one-spec-plan.md` §2.5; agent OS-M1a,
2026-12-06). Lean-first (no Rocq counterpart).

`lessorFresh γl`: the member's half of the lessor name `γl`'s ghost map's authority at `∅` and the start's slot
`lessorSlot γl` (`LessorSlot.lean`), what `NewServer` takes for its lessor (today's precondition row `Hlslot`;
`newLessor_alloc_at` consumes both). Sealed (`@[no_expose]`): the start allocates it (`lessorFresh_alloc`, with a
copy of the slot for the member's clients), the server's proof opens it (`lessorFresh_elim`), and a user that holds
the two pieces already builds it (`lessorFresh_intro`, until the migration's users, M4, allocate it).

A module of its own beside `LessorSlot.lean` (not in it) so that `LessorSlot.lean`'s importers do not rebuild.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorSlot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open go_etcd_io.etcd.server.v3.lease
open Iris Iris.BI Iris.ProofMode

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS .hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A member's fresh lessor name** (§2.5; see the file header). -/
@[no_expose] def lessorFresh (γl : GName) : IProp GF :=
  iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool LessorGV) ∗ lessorSlot γl)

theorem lessorFresh_intro (γl : GName) :
    ghostMapAuth (GF := GF) γl (1 : Qp).half (∅ : GMap Bool LessorGV) ∗ lessorSlot γl ⊢ lessorFresh γl := by
  unfold lessorFresh; exact .rfl

theorem lessorFresh_elim (γl : GName) :
    lessorFresh (GF := GF) γl ⊢ ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool LessorGV) ∗ lessorSlot γl := by
  unfold lessorFresh; exact .rfl

/-- **A fresh lessor name, allocated** (§2.5's `lessorFresh_alloc`): a name outside `used`, the member's
`lessorFresh`, and the slot (persistent) for the member's clients. -/
theorem lessorFresh_alloc (E : CoPset) (used : List GName) :
    ⊢ |={E}=> ∃ γl : GName, ⌜γl ∉ used⌝ ∗ lessorFresh (GF := GF) γl ∗ lessorSlot γl := by
  iintro
  imod (lessorSlot_alloc (GF := GF) E used) with ⟨%γl, %Hγ, Ha, #Hs⟩
  imodintro
  iexists γl
  iframe Hs
  isplitr
  · ipureintro; exact Hγ
  iapply lessorFresh_intro
  iframe Ha Hs

end fresh

end lease
end EtcdGrove
end Perennial

end
