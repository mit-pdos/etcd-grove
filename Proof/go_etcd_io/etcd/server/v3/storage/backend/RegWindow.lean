/-
**The commit point's frame** ((W-real) and B1, 2026-12-05, `notes/etcd-dist-d6.md` §13.3-13.4, §13.11).
Until (W-real) an `Unlock` window's commit point armed the snapshots' registrations with a hypothetical
update (`obsIn_win`, `armStep_win`: the view moved and the caller's wand applied, the effects dropped).
Now the move is real, before the commit (`ReadSide.lean`'s `rtCm_prep`), so the frame holds `W` in a
window too; the frame is the batch lock's inputs `obsInX` and a rest (`obsRest`), split exactly as
`certK`'s left disjunct asks, and the pieces come back after the commit (`lock_of_obsInX`).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RegLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadSide

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- (W-real, B1, 2026-12-05) **What the batch lock keeps of its pieces at a commit point besides the
inputs** (`obsInX`): the way back to its side of the tracked buckets (`rbSide_own_split`), its side of
the readers' contents, its half of the compaction flag. The commit point's frame is the inputs and this
rest (`certK`'s split, exactly). -/
def obsRest (γ : BNames) (P : BParams) (st : BSess) : IProp GF :=
  iprop((rbOwn γ (rbData P st.S) -∗ rbSide γ P (rbData P st.S) (tkI P st)) ∗ rbrSide γ P st ∗
    (∃ (f : Nat) (g : FkG), monoNatAuthOwn γ.fk (1 : Qp).half f ∗ fkVR γ g ∗ ⌜fkOkG P f g st⌝) ∗
    okHalf γ P st)

/-- (W-real, B1) **The batch lock's inputs from its own pieces**, at the logical view `Lx` the commit
leaves (the deleted entries agreeing with it), and the rest. -/
theorem obsInX_of_lock (γ : BNames) (P : BParams) (W Pk : IProp GF) (st : BSess) (Lx : VData)
    (hd : dlsOk P st Lx) :
    iprop(W ∗ Pk ∗ ghostVar γ.view (1 : Qp).half.half Lx ∗ thinV γ (sData P st.S) Lx ∗
      trkSide γ P st ∗ fkHalf γ P st) ⊢
    iprop(obsInX (GF := GF) γ P W Pk st.S (dlR P st.dl) ∗ obsRest γ P st ∗ dpdHalf γ P st) := by
  unfold obsInX viewAtD trkSide trkHalf fkHalf fkHalfF hkOwn obsRest
  iintro ⟨HW, HPk, Hv, #Hpre, ⟨⟨Hhk, Hrb⟩, Hrbr⟩, ⟨⟨Hfk, Hfkd, Hdls⟩, Hokh, Hdpd⟩⟩
  -- (#102 item 11 stage 2) the writer's contents are well formed where the storage version is value-checked
  icases Hfk with ⟨%fw, %gw, Hfk, #Hgw, %Hokw⟩
  have Hwf : P.VK = true → hvWfD P st.S := fun hV => (Hokw.1.2.2 (Hokw.2.1.2 hV)).2.1
  ihave Hfk : iprop(∃ (f : Nat) (g : FkG), monoNatAuthOwn γ.fk (1 : Qp).half f ∗ fkVR γ g ∗ ⌜fkOkG P f g st⌝) $$ [Hfk]
  · iexists fw, gw; iframe Hfk Hgw; ipureintro; exact Hokw
  icases rbSide_own_split γ P _ _ $$ Hrb with ⟨Hrb, Hback⟩
  isplitl [HW HPk Hv Hhk Hrb Hfkd Hdls]
  · iframe HW HPk Hhk Hfkd Hdls Hrb
    isplitl
    · iexists Lx
      unfold viewQ
      iframe Hv Hpre
      ipureintro; exact dlVd_of_dlsOk hd
    · ipureintro; exact Hwf
  · iframe Hback Hrbr Hfk Hokh Hdpd

/-- (W-real, B1) **The batch lock's pieces back from the inputs and the rest**, the quarter's logical view
pinned by the readers' quarter (`viewAtD`'s witness may have changed, the view's value cannot). -/
theorem lock_of_obsInX (γ : BNames) (P : BParams) (W Pk : IProp GF) (st : BSess) (Lx : VData) :
    iprop(obsInX (GF := GF) γ P W Pk st.S (dlR P st.dl) ∗ obsRest γ P st ∗
      ghostVar γ.view (1 : Qp).half.half Lx ∗ dpdHalf γ P st) ⊢
    iprop(W ∗ Pk ∗ ghostVar γ.view (1 : Qp).half.half Lx ∗ ghostVar γ.view (1 : Qp).half.half Lx ∗
      trkSide γ P st ∗ fkHalf γ P st) := by
  unfold obsInX viewAtD viewQ trkSide trkHalf fkHalf fkHalfF hkOwn obsRest
  iintro ⟨⟨HW, HPk, ⟨%L, ⟨Hv, -⟩, -⟩, Hdls, Hhk, Hrb, Hfkd, -⟩, ⟨Hback, Hrbr, Hfk, Hokh⟩, Hpin, Hdpd⟩
  icombine Hv Hpin gives %HL
  have hL : L = Lx := HL.2
  subst hL
  ihave Hrb := Hback $$ Hrb
  iframe HW HPk Hv Hpin Hhk Hrb Hrbr Hfk Hfkd Hdls Hokh Hdpd

/-- (W-real) The client's resource and the window's `Qw` back together. -/
theorem wq_join (win : Bool) (W Qw : IProp GF) :
    iprop(W ∗ (if win then Qw else emp)) ⊢ (if win then iprop(W ∗ Qw) else W) := by
  cases win
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨HW, -⟩
    iexact HW
  · simp only [↓reduceIte]
    iintro ⟨HW, HQ⟩
    iframe HW HQ

end lemmas

end backend
end EtcdGrove
end Perennial
