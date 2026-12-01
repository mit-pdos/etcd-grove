-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/CutWitV.lean` (etc/copy-part.py; rerun it, do not edit).
/-
# The volatile divergence clause's laws (2026-11-30, #66 tier 2, T2 stage 1b: F4)

`cutWitV γ id D0 b l` (`GhostState.lean`): every position of the volatile log `(b, l)` new to the
last cut's durable state `D0` has a witness (`witE`). How each log-changing step keeps it is with
`ownRaftGhost`'s steps (since step 2a, 2026-11-30: `durWit`, its last conjunct): `cutWitV_reset`,
`cutWitV_ext`, `cutWitV_append_self` and the `durWit_*` laws in `GhostState.lean`, the ones of a
received message (`cutWitV_accept`, `cutWitV_restore`, `durWit_accept`, `durWit_restore`) in
`Refinement.lean`. Here, how the cut uses it:

* `cutWitV_cut`: at the cut, the batch's first new position's witness as `cutWitM` (what the lag
  cut laws take), given the `RawNode`'s (H1) a pending snapshot is the volatile base, (H2) without
  one, the batch's first entry is in the volatile log (stage 3). (2026-12-01, T2 phase 4b, step 4)
  `witE` has no message disjunct any more: the receive turns the message's F3 (`msgF3`, carried on
  the network by `isRaftMsg`) into `witE`'s own (`durWit_accept`, `durWit_restore`), so the cut
  needs F3 of no message (`witDis_elim` and the hypothesis `□ ∀ m, isMessage γ m -∗ msgF3 γ m` gone).

The packet's "T2" (`notes/kvraft-noatomic-packet.md`); `/shared/tmp/i66/tier2-plan.md` 2.4.
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section laws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- (2026-11-30, T2) **The cut-side lemma**: at a cut of the batch `D0.next … snap es` where `CutOk`
allows a lag cut (`snap` or at least one entry), the volatile clause of the node's log `(b, l)`
against `D0` gives the batch's divergence witness as the lag cut laws take it (`cutWitM`), given (H1) a pending snapshot is the volatile base, (H2) without one, the
batch's first entry is in the volatile log (stage 3, the `RawNode`'s `Ready`), and (H0, step 2b) is
not a position of the bootstrap log (whose witness, `witE`'s boot case, `cutWitM` does not have: the
boot `Ready`'s lag cut needs `cutWit`'s boot case, `okL`'s third, the packet's "T2"). -/
theorem cutWitV_cut (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l : List EntryM)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    CutOk D0 snap es k → (snap.isSome ∨ 0 < k) →
    (∀ sn, snap = some sn → entryID.mk sn.Metadata'.Term' sn.Metadata'.Index' = b) →
    (snap = none → ∀ e0, es.head? = some e0 → e0 ∈ l) →
    (snap = none → ∀ e0, es.head? = some e0 → plogTermAt base0 γ.reBoot e0.Index' ≠ some e0.Term') →
    ⊢ cutWitV (GF := GF) γ id D0 b l -∗ cutWitM γ id D0 snap es := by
  intro Hcut Hk H1 H2 H0
  iintro #Hw
  iunfold cutWitV at Hw
  icases Hw with ⟨#HA, #HB⟩
  obtain ⟨Hk0, Hc⟩ := Hcut
  cases snap with
  | some sn =>
    have Hb := H1 sn rfl
    subst Hb
    ihave #Hwe := HA $$ %(⟨Hc.1, Hc.2⟩ : DNew D0 _)
    iunfold witE at Hwe
    icases Hwe with (⟨%L', %X, #HX, %Hp, Hdis, Hcm⟩ | %Hbt)
    rotate_left
    · exact absurd Hbt.1 (by decide)
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis]
    · icases Hdis with (%H | #H)
      · ileft; ipureintro
        intro f hf
        simp only [firstNew, Option.some.injEq] at hf
        subst hf; exact H
      · iright; iexact H
    icases Hcm with (%H | #H)
    · exact absurd H (by decide)
    · iexact H
  | none =>
    have Hk' : 0 < k := by
      rcases Hk with h | h
      · exact absurd h (by simp)
      · exact h
    obtain ⟨e0, rest, rfl⟩ : ∃ e0 rest, es = e0 :: rest := by
      cases es with
      | nil =>
        rcases Hk0 with h | h
        · omega
        · simp at h
      | cons e0 rest => exact ⟨e0, rest, rfl⟩
    have Hn := Hc (by omega) e0 rfl
    have Hmem := H2 rfl e0 rfl
    ihave #Hwe := HB $$ %e0 %(⟨Hmem, Hn.1, Hn.2.2⟩ : e0 ∈ l ∧ DNew D0 (entId e0))
    iunfold witE at Hwe
    icases Hwe with (⟨%L', %X, #HX, %Hp, Hdis, -⟩ | %Hbt)
    rotate_left
    · exact absurd Hbt.2 (H0 rfl e0 rfl)
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis]
    · icases Hdis with (%H | #H)
      · ileft; ipureintro
        intro f hf
        simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
        subst hf; exact H
      · iright; iexact H
    ipureintro; trivial

/-- (2026-12-01, #66 tier 2, T2 stage 3) **The lag cut's witness from the `Ready`'s** (`lagWit`, the
`RawNode`'s hand-out): `cutWitV_cut`, H1 and H2 from the hand-out, H0 from a cluster without a
bootstrap log (no position is the bootstrap log's: the batch's first entry is above the base). -/
theorem lagWit_cutWitM (γ : RaftNames) (id : w64) (D : RaftState) (snap : Option SnapshotM)
    (es : List EntryM) (k : Nat) :
    γ.reBoot = [] → CutOk D snap es k → (snap.isSome ∨ 0 < k) →
    ⊢ lagWit (GF := GF) γ id D snap es -∗ cutWitM γ id D snap es := by
  intro Hb Hcut Hk
  iintro #Hw
  iunfold lagWit at Hw
  icases Hw with ⟨%b, %l, #Hw, %H⟩
  obtain ⟨H1, H2⟩ := H
  iapply cutWitV_cut γ id D b l snap es k Hcut Hk H1 H2 ?_ $$ Hw
  intro Hs e0 he0 h
  subst Hs
  have Hk0 : k ≠ 0 := by
    rcases Hk with h' | h'
    · exact absurd h' (by simp)
    · omega
  have Hc := Hcut.2
  simp only at Hc
  have Hx := (Hc Hk0 e0 he0).1
  have := uint_Z_nonneg D.base.index'
  rw [Hb] at h
  unfold plogTermAt at h
  rw [base0_index] at h
  rw [if_neg (by omega), if_neg (by omega)] at h
  simp at h

end laws

end EtcdGrove
end Perennial
