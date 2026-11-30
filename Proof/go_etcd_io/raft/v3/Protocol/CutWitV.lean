/-
# The volatile divergence clause's laws (2026-11-30, #66 tier 2, T2 stage 1b: F4)

`cutWitV γ id D0 b l` (`GhostState.lean`): every position of the volatile log `(b, l)` new to the
last cut's durable state `D0` has a witness (`witE`). How each log-changing step keeps it is with
`ownRaftGhost`'s steps (since step 2a, 2026-11-30: `durWit`, its last conjunct): `cutWitV_reset`,
`cutWitV_ext`, `cutWitV_append_self` and the `durWit_*` laws in `GhostState.lean`, the ones of a
received message (`cutWitV_accept`, `cutWitV_restore`, `durWit_accept`, `durWit_restore`) in
`Refinement.lean`. Here, how the cut uses it:

* `witDis_elim`: F3 of every message removes the interim disjunct (the message itself);
* `cutWitV_cut`: at the cut, the batch's first new position's witness as `cutWitM` (what the lag
  cut laws take), given F3 of every message (stage 2's `isMessage_msgF3`, a hypothesis until then)
  and the `RawNode`'s (H1) a pending snapshot is the volatile base, (H2) without one, the batch's
  first entry is in the volatile log (stage 3).

The packet's "T2" (`notes/kvraft-noatomic-packet.md`); `/shared/tmp/i66/tier2-plan.md` 2.4.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.EnterCutLag

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section laws
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-- F3 of an append request. -/
theorem msgF3_app (γ : RaftNames) (m : Msg) :
    m.ty = .app →
    ⊢ msgF3 (GF := GF) γ m -∗ ⌜∀ e ∈ m.entries, e.Term' = m.term⌝ ∨ ∃ i, ackFrag γ m.dst m.term i := by
  intro Hty
  unfold msgF3; rw [Hty]
  iintro H; iexact H

/-- F3 of a snapshot message. -/
theorem msgF3_snap (γ : RaftNames) (m : Msg) :
    m.ty = .snap →
    ⊢ msgF3 (GF := GF) γ m -∗ ⌜m.logterm = m.term⌝ ∨ ∃ i, ackFrag γ m.dst m.term i := by
  intro Hty
  unfold msgF3; rw [Hty]
  iintro H; iexact H

/-- (2026-11-30, T2) **F3 discharges the interim disjunct**: with F3 of every message, a witness's
disjunct is `cutWitM`'s (the message's term is `L'`: all of the message is of it, or the receiver
acknowledged it). -/
theorem witDis_elim (γ : RaftNames) (id : w64) (D0 : RaftState) (L' : w64) (f : entryID) :
    ⊢ (□ ∀ m, isMessage (GF := GF) γ m -∗ msgF3 γ m) -∗
      (⌜L' = D0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨ (∃ i, ackFrag γ id L' i) ∨
        ∃ m, isMessage γ m ∗ ⌜MsgCarries id L' f m⌝) -∗
      (⌜L' = D0.term ∨ uint.Z L' ≤ uint.Z f.term'⌝ ∨ ∃ i, ackFrag γ id L' i) := by
  iintro #HF H
  icases H with (%H | #H | ⟨%m, #Hm, %Hc⟩)
  · ileft; ipureintro; exact H
  · iright; iexact H
  obtain ⟨Ht, Hd, Hk⟩ := Hc
  subst Ht; subst Hd
  ihave #H3 := HF $$ %m Hm
  rcases Hk with ⟨Hty, e, He, Hef⟩ | ⟨Hty, Hf⟩
  · subst Hef
    icases msgF3_app γ m Hty $$ H3 with (%Hall | #Ha)
    · ileft; ipureintro; right
      have h := Hall e He
      show uint.Z m.term ≤ uint.Z e.Term'
      exact Int.le_of_eq (by rw [h])
    · iright; iexact Ha
  · subst Hf
    icases msgF3_snap γ m Hty $$ H3 with (%Hlt | #Ha)
    · ileft; ipureintro; right
      show uint.Z m.term ≤ uint.Z m.logterm
      exact Int.le_of_eq (by rw [Hlt])
    · iright; iexact Ha

/-- (2026-11-30, T2) **The cut-side lemma**: at a cut of the batch `D0.next … snap es` where `CutOk`
allows a lag cut (`snap` or at least one entry), the volatile clause of the node's log `(b, l)`
against `D0` gives the batch's divergence witness as the lag cut laws take it (`cutWitM`), given F3
of every message (stage 2) and (H1) a pending snapshot is the volatile base, (H2) without one, the
batch's first entry is in the volatile log (stage 3, the `RawNode`'s `Ready`), and (H0, step 2b) is
not a position of the bootstrap log (whose witness, `witE`'s boot case, `cutWitM` does not have: the
boot `Ready`'s lag cut needs `cutWit`'s boot case, `okL`'s third, the packet's "T2"). -/
theorem cutWitV_cut (γ : RaftNames) (id : w64) (D0 : RaftState) (b : entryID) (l : List EntryM)
    (snap : Option SnapshotM) (es : List EntryM) (k : Nat) :
    CutOk D0 snap es k → (snap.isSome ∨ 0 < k) →
    (∀ sn, snap = some sn → entryID.mk sn.Metadata'.Term' sn.Metadata'.Index' = b) →
    (snap = none → ∀ e0, es.head? = some e0 → e0 ∈ l) →
    (snap = none → ∀ e0, es.head? = some e0 → plogTermAt base0 γ.reBoot e0.Index' ≠ some e0.Term') →
    ⊢ (□ ∀ m, isMessage (GF := GF) γ m -∗ msgF3 γ m) -∗ cutWitV γ id D0 b l -∗
      cutWitM γ id D0 snap es := by
  intro Hcut Hk H1 H2 H0
  iintro #HF #Hw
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
    ihave Hdis' := witDis_elim γ id D0 L' _ $$ HF Hdis
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis']
    · icases Hdis' with (%H | #H)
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
    ihave Hdis' := witDis_elim γ id D0 L' _ $$ HF Hdis
    unfold cutWitM
    iexists L', X
    isplitr; · iexact HX
    isplitr
    · ipureintro
      refine ⟨Hp.1, fun f hf => ?_⟩
      simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
      subst hf; exact Hp.2
    isplitl [Hdis']
    · icases Hdis' with (%H | #H)
      · ileft; ipureintro
        intro f hf
        simp only [firstNew, List.head?_cons, Option.map_some, Option.some.injEq] at hf
        subst hf; exact H
      · iright; iexact H
    ipureintro; trivial

end laws

end EtcdGrove
end Perennial
