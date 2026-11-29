/-
# A batch cut part way (2026-11-29, #66 landing point A)

A durable client that writes a `Ready` as several durable writes (its snapshot, then its entries,
in chunks, then its hard state: etcd's order) stands, between two of them, at a state the batch
passes through: `RaftState.cutAt S0 snap es k`, the batch's snapshot and first `k` entries written,
its term and vote not (`Protocol/RaftState.lean`). For a batch that keeps the term and the vote this
module gives that state's durable invariants (`durPers_cut`), and the laws that move the durable
half there, live (`raft_cutQ`) or at a crash (`raft_crash_cutQ`), the batch staying queued: nothing
of it is minted until it is entered whole (`raft_enter`), at the write that completes it.

`notes/kvraft-noatomic-design.md`, sections 1 and 4.
-/
module

public import Proof.go_etcd_io.raft.v3.Protocol.Enter

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI GMap go_etcd_io.raft.v3

section cut
variable [GooseExts]
variable {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]

/-! ### `durPers_cut`'s helpers -/

/-- The commit bounds of a durable state. -/
theorem durPers_commit_bounds (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    durPers (GF := GF) γ id S E ⊢
      ⌜uint.Z S.base.index' ≤ uint.Z S.commit ∧ uint.Z S.commit ≤ plogLastIndexZ S.base S.ents⌝ := by
  unfold durPers
  iintro ⟨%kd, %fp, %Hp, -⟩
  ipureintro; exact ⟨Hp.2.2.2.2.2.2.2.1, Hp.2.2.2.2.2.2.2.2⟩

/-- `plogTruncateAppend` onto an empty log. -/
theorem plogTruncateAppend_nil (b : entryID) (M : List EntryM) : plogTruncateAppend b [] M = M := by
  cases M <;> simp [plogTruncateAppend]

/-- `appendEnts` of a batch whose first entry is above the base. -/
theorem appendEnts_cons_above (b : entryID) (s : List EntryM) (e0 : EntryM) (L : List EntryM) :
    uint.Z b.index' < uint.Z e0.Index' →
    appendEnts b s (e0 :: L) = s.take (uint.Z e0.Index' - uint.Z b.index' - 1).toNat ++ e0 :: L := by
  intro h
  simp only [appendEnts, show (uint.Z b.index' + 1 - uint.Z e0.Index').toNat = 0 by omega,
    List.drop_zero, plogTruncateAppend]

/-- After a snapshot, a batch's first `k` entries are a prefix of the batch's. -/
theorem appendEnts_nil_take_prefix (b : entryID) (es : List EntryM) (k : Nat) :
    appendEnts b [] (es.take k) <+: appendEnts b [] es := by
  cases es with
  | nil => simp
  | cons e L =>
    cases k with
    | zero => simp [appendEnts]
    | succ k =>
      simp only [List.take_succ_cons, appendEnts, plogTruncateAppend_nil]
      rw [show e :: L.take k = (e :: L).take (k + 1) from rfl, List.drop_take]
      exact List.take_prefix _ _

/-- `klOkD` depends only on the term and the vote. -/
theorem klOkD_congr (γ : RaftNames) (id : w64) (S S2 : RaftState) (kd : Option w64) :
    S.term = S2.term → S.vote = S2.vote → ⊢ klOkD (GF := GF) γ id S kd -∗ klOkD γ id S2 kd := by
  intro h1 h2
  cases kd with
  | none => simp only [klOkD]; iintro H; iexact H
  | some l => simp only [klOkD, h1, h2]; iintro H; iexact H

/-- **A history in a cut log** `FH`, a prefix (by terms) of `F'` that ends at or above `x`, where
`F'` and `F0` conflict: where `FH` has a term it is `F'`'s; above its end, the conflict at `x`
(`F0`'s and `F'`'s histories there) is a divergence at or below. -/
theorem hist_cut (γ : RaftNames) (F0 F' FH : List EntryM) (t i x : w64) (B : Int) :
    0 < uint.Z x →
    plogTermAt base0 F0 x ≠ plogTermAt base0 F' x →
    (∀ j, (plogTermAt base0 FH j).isSome → plogTermAt base0 FH j = plogTermAt base0 F' j) →
    (∀ j, plogTermAt base0 FH j = none → uint.Z x ≤ uint.Z j) →
    ⊢ hist (GF := GF) γ F0 t i B -∗ hist γ F' t i B -∗ hist γ FH t i B := by
  intro Hx0 Hne Hag Hnone
  iintro #H0 #H1
  unfold hist
  iintro %j %Hj
  cases HFj : plogTermAt base0 FH j with
  | some y =>
    have Heq := Hag j (by rw [HFj]; rfl)
    rw [HFj] at Heq
    ihave H1' := H1 $$ %j %Hj
    icases H1' with (⟨%X, #HX, %HXj⟩ | #Hc)
    · ileft; iexists X; iframe HX; ipureintro
      exact ⟨HXj.1, by rw [HXj.2, ← Heq]⟩
    · iright; iexact Hc
  | none =>
    have Hxj := Hnone j HFj
    ihave A := H0 $$ %x %(And.intro Hx0 (by omega))
    ihave B := H1 $$ %x %(And.intro Hx0 (by omega))
    icases A with (⟨%X1, #HX1, %HX1⟩ | ⟨%j1, %Y1, %Y2, %Hj1, #HY1, #HY2, %HY⟩)
    · icases B with (⟨%X2, #HX2, %HX2⟩ | ⟨%j2, %Z1, %Z2, %Hj2, #HZ1, #HZ2, %HZ⟩)
      · iright; iexists x, X1, X2
        isplitr; · ipureintro; omega
        isplitr; · iexact HX1
        isplitr; · iexact HX2
        ipureintro
        refine ⟨HX1.1, HX2.1, ?_⟩
        rw [HX1.2, HX2.2]; exact Hne
      · iright; iexists j2, Z1, Z2
        isplitr; · ipureintro; omega
        isplitr; · iexact HZ1
        isplitr; · iexact HZ2
        ipureintro; exact HZ
    · iright; iexists j1, Y1, Y2
      isplitr; · ipureintro; omega
      isplitr; · iexact HY1
      isplitr; · iexact HY2
      ipureintro; exact HY

/-- **One acknowledgement in a cut log** (`(b', esH)`, a prefix of the batch's log `(b', es')`):
an acknowledgement of `S0.term` above the cut's commit `cH` agrees with both full logs (`S0`'s
and the batch's: above their commits by `durPers`, below by R4, `restart_ack_one`), so the two
agree up to it, so it is below the conflict `x`, within the cut log, where the cut log is the
batch's. -/
theorem cut_ack_one (γ : RaftNames) (S0 : RaftState) (F0 F' : List EntryM) (b' : entryID)
    (es' esH : List EntryM) (c' cH x : w64) (k : w64 × w64) :
    PlogWf base0 F0 → PlogWf base0 F' →
    uint.Z S0.commit ≤ plogLastIndexZ base0 F0 → uint.Z S0.base.index' ≤ uint.Z S0.commit →
    (∀ j, uint.Z S0.base.index' ≤ uint.Z j → plogTermAt S0.base S0.ents j = plogTermAt base0 F0 j) →
    plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 F0 →
    uint.Z c' ≤ plogLastIndexZ base0 F' → uint.Z b'.index' ≤ uint.Z c' →
    (∀ j, uint.Z b'.index' ≤ uint.Z j → plogTermAt b' es' j = plogTermAt base0 F' j) →
    plogLastIndexZ b' es' = plogLastIndexZ base0 F' →
    esH <+: es' → uint.Z b'.index' ≤ uint.Z cH → uint.Z S0.base.index' ≤ uint.Z b'.index' →
    uint.Z x ≤ plogLastIndexZ b' esH →
    plogTermAt base0 F0 x ≠ plogTermAt base0 F' x →
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        logRecs γ base0 F' ∗ commitIn γ F' c' S0.term) ∗
      iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
          ackAgree γ S0.base S0.ents k.1 k.2) ∗
        ackInF γ k.1 k.2 ∗
        (∀ (_ : k.1 = S0.term ∧ uint.Z c' < uint.Z k.2), ackAgree γ b' es' k.1 k.2)) ⊢
    iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 F0 ∗ commitIn γ F0 S0.commit S0.term ∗
        logRecs γ base0 F' ∗ commitIn γ F' c' S0.term) ∗
      iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2), ackAgree γ b' esH k.1 k.2) := by
  intro HwF0 HwF' HcL0 HsC0 HtS0 HlS0 HcL' HsC' HtS' HlS' Hpre HbcH Hb0 HxL Hconf
  iintro ⟨⟨Htbl, #HrF0, #Hci0, #HrF', #Hci'⟩, ⟨#Hag0, #Hai, #Hag'⟩⟩
  by_cases Hk : ¬ (k.1 = S0.term ∧ uint.Z cH < uint.Z k.2)
  · iframe Htbl HrF0 Hci0 HrF' Hci'
    iintro %h; exact absurd h Hk
  obtain ⟨Hk1, Hk2⟩ := Classical.not_not.mp Hk
  icases restart_ack_one γ S0 F0 S0.base S0.ents S0.base.index' k HwF0 HcL0 HsC0 HtS0 HlS0
      HtS0 HlS0 (Int.le_refl _) $$ [Htbl] with ⟨⟨Htbl, -, -⟩, #Hr0⟩
  · iframe Htbl HrF0 Hci0 Hag0 Hai
  icases restart_ack_one γ ({ S0 with base := b', ents := es', commit := c' } : RaftState)
      F' b' es' b'.index' k HwF' HcL' HsC' HtS' HlS' HtS' HlS' (Int.le_refl _)
      $$ [Htbl] with ⟨⟨Htbl, -, -⟩, #Hr'⟩
  · iframe Htbl HrF' Hci' Hag' Hai
  ihave #A0 := Hr0 $$ %(And.intro Hk1 (by omega))
  ihave #A1 := Hr' $$ %(And.intro Hk1 (by omega))
  iunfold ackAgree at A0 A1
  icases A0 with ⟨%Hi0, %X0, #HX0, %HX0e⟩
  icases A1 with ⟨%Hi1, %X1, #HX1, %HX1e⟩
  icases leadFull_agree γ k.1 X0 X1 k.2 HX0e.1 HX1e.1 $$ HX0 HX1 with %HXX
  have HF0i : plogTermAt base0 F0 k.2 = plogTermAt base0 X0 k.2 := by
    rw [HX0e.2, HtS0 k.2 (by omega)]
  have HF1i : plogTermAt base0 F' k.2 = plogTermAt base0 X1 k.2 := by
    rw [HX1e.2, HtS' k.2 (by omega)]
  have Hsi : (plogTermAt base0 F0 k.2).isSome := by rw [HF0i]; exact HX0e.1
  icases full_match γ F0 F' k.2 HwF0 HwF' Hsi (by rw [HF0i, HF1i, HXX]) $$ HrF0 HrF' with %Hm
  have Hxi : uint.Z k.2 < uint.Z x := by
    refine Int.lt_of_not_ge (fun Hc => Hconf (Hm x (by omega)))
  iframe Htbl HrF0 Hci0 HrF' Hci'
  iintro %_
  unfold ackAgree
  isplitr; · ipureintro; omega
  iexists X1
  iframe HX1
  ipureintro
  refine ⟨HX1e.1, ?_⟩
  rw [HX1e.2]
  exact plogTermAt_prefix b' esH es' k.2 Hpre
    (plogTermAt_in_range _ _ _ ⟨by omega, by omega⟩)

/-- **`durPers_cut`, generic**: the cut state `{S0 with base := b', ents := esH, commit := cH}`, its
log a prefix of the batch's `(b', es')` reaching a conflict `x` with `S0`'s log, and its commit
certified by `S0` (same base, at or below `S0.commit`, agreeing there) or at the batch's base. -/
theorem durPers_cut_gen (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (b' : entryID) (es' esH : List EntryM) (c' cH x : w64) :
    ↑(raftLogN γ) ⊆ E → DurLe E0 W →
    esH <+: es' →
    (uint.Z S0.base.index' ≤ uint.Z S0.commit → uint.Z b'.index' ≤ uint.Z cH) →
    uint.Z cH ≤ plogLastIndexZ b' esH →
    uint.Z S0.base.index' ≤ uint.Z b'.index' →
    uint.Z S0.base.index' < uint.Z x → uint.Z b'.index' ≤ uint.Z x →
    uint.Z x ≤ plogLastIndexZ b' esH →
    plogTermAt S0.base S0.ents x ≠ plogTermAt b' es' x →
    ((S0.base = b' ∧ uint.Z cH ≤ uint.Z S0.commit ∧
        plogTermAt b' esH cH = plogTermAt S0.base S0.ents cH) ∨
      uint.Z cH ≤ uint.Z b'.index') →
    ⊢ durPers (GF := GF) γ id S0 E0 -∗
      durPers γ id ({ S0 with base := b', ents := es', commit := c' } : RaftState) W -∗
      durFrags γ id E0 ={E}=∗
      durPers γ id ({ S0 with base := b', ents := esH, commit := cH } : RaftState) E0 := by
  intro HlE HDle Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf Hsrc
  iintro #Hd0 #Hd' #Hfr
  iunfold durPers at Hd0 Hd'
  icases Hd0 with ⟨%kd0, %fp0, %Hp0, #HrS0, -, #Hfp0, #Hvl0, #Hhs0, #Hkl0, #Hag0, #Hci0, #Hc0,
    #Hinv, #HaiW⟩
  icases Hd' with ⟨%kd', %fp', %Hp', #HrS', #Hbo', #Hfp', -, #Hhs', #Hkl', #Hag', #Hci', #Hc',
    -, -⟩
  obtain ⟨Hvh0, Hak0, Hcp0, Hev0, Hfull0, Hwf0, -, HsC0, HcL0⟩ := Hp0
  replace HbcH := HbcH HsC0
  obtain ⟨-, -, -, -, Hfull', Hwf', Hterms', HsC', HcL'⟩ := Hp'
  replace Hfull' : FullOk b' fp' := Hfull'
  replace Hwf' : PlogWf b' es' := Hwf'
  replace Hterms' : ∀ (j y : w64), plogTermAt base0 (fp' ++ es') j = some y →
      uint.Z y ≤ uint.Z S0.term := Hterms'
  replace HsC' : uint.Z b'.index' ≤ uint.Z c' := HsC'
  replace HcL' : uint.Z c' ≤ plogLastIndexZ b' es' := HcL'
  -- the full logs
  have HwF0 : PlogWf base0 (fp0 ++ S0.ents) := full_wf _ _ _ Hfull0 Hwf0
  have HwF' : PlogWf base0 (fp' ++ es') := full_wf _ _ _ Hfull' Hwf'
  have HwfH : PlogWf b' esH := PlogWf_prefix _ _ _ Hpre Hwf'
  have HwFH : PlogWf base0 (fp' ++ esH) := full_wf _ _ _ Hfull' HwfH
  have HpreF : fp' ++ esH <+: fp' ++ es' := (List.prefix_append_right_inj fp').mpr Hpre
  ihave #HrF0 := logRecs_full γ S0.base fp0 S0.ents Hfull0 $$ Hfp0 HrS0
  ihave #HrF' := logRecs_full γ b' fp' es' Hfull' $$ Hfp' HrS'
  ihave #HrFH : logRecs γ base0 (fp' ++ esH) $$ []
  · rw [List.prefix_iff_eq_take.mp HpreF]; iapply logRecs_take γ _ _ $$ HrF'
  have HlenFp : (fp'.length : Int) = uint.Z b'.index' := Hfull'.1
  ihave #HrH : logRecs γ b' esH $$ []
  · have H1 : (fp' ++ esH).take fp'.length = fp' := List.take_left
    have H2 : (fp' ++ esH).drop fp'.length = esH := List.drop_left
    have Hd := logRecs_drop (GF := GF) γ (fp' ++ esH) b' fp'.length (by rw [H1]; exact Hfull')
      HlenFp.symm
    rw [H2] at Hd
    iapply Hd $$ HrFH
  have HlS0 : plogLastIndexZ S0.base S0.ents = plogLastIndexZ base0 (fp0 ++ S0.ents) :=
    (full_last_index _ _ _ Hfull0).symm
  have HlS' : plogLastIndexZ b' es' = plogLastIndexZ base0 (fp' ++ es') :=
    (full_last_index _ _ _ Hfull').symm
  have HlSH : plogLastIndexZ b' esH = plogLastIndexZ base0 (fp' ++ esH) :=
    (full_last_index _ _ _ Hfull').symm
  have HtS0 : ∀ j, uint.Z S0.base.index' ≤ uint.Z j →
      plogTermAt S0.base S0.ents j = plogTermAt base0 (fp0 ++ S0.ents) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull0 hj).symm
  have HtS' : ∀ j, uint.Z b'.index' ≤ uint.Z j →
      plogTermAt b' es' j = plogTermAt base0 (fp' ++ es') j :=
    fun j hj => (full_term_at _ _ _ _ Hfull' hj).symm
  have HtSH : ∀ j, uint.Z b'.index' ≤ uint.Z j →
      plogTermAt b' esH j = plogTermAt base0 (fp' ++ esH) j :=
    fun j hj => (full_term_at _ _ _ _ Hfull' hj).symm
  have HlenPre : plogLastIndexZ b' esH ≤ plogLastIndexZ b' es' := by
    unfold plogLastIndexZ; have := Hpre.length_le; omega
  have HconfF : plogTermAt base0 (fp0 ++ S0.ents) x ≠ plogTermAt base0 (fp' ++ es') x := by
    rw [← HtS0 x (by omega), ← HtS' x Hxb]; exact Hconf
  have HagH : ∀ j, (plogTermAt base0 (fp' ++ esH) j).isSome →
      plogTermAt base0 (fp' ++ esH) j = plogTermAt base0 (fp' ++ es') j :=
    fun j hj => (plogTermAt_prefix _ _ _ j HpreF hj).symm
  have HnoneH : ∀ j, plogTermAt base0 (fp' ++ esH) j = none → uint.Z x ≤ uint.Z j := by
    intro j hj
    rcases (plogTermAt_none_range _ _ _).mp hj with h | h
    · rw [base0_index] at h; have := uint_Z_nonneg j; omega
    · rw [← HlSH] at h; omega
  -- the known leader and the bound
  obtain ⟨kdH, HkdH, HB0, HB'⟩ : ∃ kdH : Option w64, (kdH = kd0 ∨ kdH = kd') ∧
      bndD S0 kd0 ≤ bndD ({ S0 with base := b', ents := esH, commit := cH } : RaftState) kdH ∧
      bndD ({ S0 with base := b', ents := es', commit := c' } : RaftState) kd' ≤
        bndD ({ S0 with base := b', ents := esH, commit := cH } : RaftState) kdH := by
    cases kd0 with
    | some l => exact ⟨some l, .inl rfl, by simp only [bndD]; omega,
        by cases kd' <;> simp only [bndD] <;> omega⟩
    | none => exact ⟨kd', .inr rfl, by cases kd' <;> simp only [bndD] <;> omega,
        by cases kd' <;> simp only [bndD] <;> omega⟩
  ihave #HklH : klOkD γ id ({ S0 with base := b', ents := esH, commit := cH } : RaftState) kdH $$ []
  · rcases HkdH with rfl | rfl
    · iapply klOkD_congr γ id S0 ({ S0 with base := b', ents := esH, commit := cH } : RaftState) _ rfl rfl $$ Hkl0
    · iapply klOkD_congr γ id ({ S0 with base := b', ents := es', commit := c' } : RaftState)
        ({ S0 with base := b', ents := esH, commit := cH } : RaftState) _ rfl rfl $$ Hkl'
  -- the acknowledgements' agreement, by the vote table
  ihave #Hai := HaiW $$ Hfr
  ihave #Hli := raftCommitInv_log γ $$ Hinv
  unfold raftLogInv
  iinv Hli with Hb Hclose
  iunfold raftLogInvBody at Hb
  icases Hb with ⟨%l, >Hauth, >Hjust, >Htbl, >Hwt, >Hrest⟩
  icases bigSepM_keep (iprop(votesTbl (GF := GF) γ ∗ logRecs γ base0 (fp0 ++ S0.ents) ∗
      commitIn γ (fp0 ++ S0.ents) S0.commit S0.term ∗ logRecs γ base0 (fp' ++ es') ∗
      commitIn γ (fp' ++ es') c' S0.term))
      (fun k _ => iprop((∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
          ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2) ∗ ackInF γ k.1 k.2 ∗
        (∀ (_ : k.1 = S0.term ∧ uint.Z c' < uint.Z k.2), ackAgree γ b' es' k.1 k.2)))
      (fun k _ => iprop(∀ (_ : k.1 = S0.term ∧ uint.Z cH < uint.Z k.2),
        ackAgree (GF := GF) γ b' esH k.1 k.2))
      E0.acks (fun k _ => cut_ack_one γ S0 (fp0 ++ S0.ents) (fp' ++ es') b' es' esH c' cH x k
        HwF0 HwF' (by rw [← HlS0]; exact HcL0) HsC0 HtS0 HlS0 (by rw [← HlS']; exact HcL') HsC'
        HtS' HlS' Hpre HbcH Hb0 HxL HconfF)
      $$ [Htbl] with ⟨⟨Htbl, -⟩, #Hres⟩
  · iframe Htbl HrF0 Hci0 HrF' Hci'
    iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (HDle.2.1 k (by have hk2 : E0.acks !! k = some u := hk; rw [hk2]; rfl))
    isplitr
    · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
          ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2)) hk) $$ Hag0
    isplitr
    · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        ackInF (GF := GF) γ k.1 k.2) hk) $$ Hai
    · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
        iprop(∀ (_ : k.1 = S0.term ∧ uint.Z c' < uint.Z k.2),
          ackAgree (GF := GF) γ b' es' k.1 k.2)) hk') $$ Hag'
  imod Hclose $$ [Hauth Hjust Htbl Hwt Hrest] with -
  · inext; unfold raftLogInvBody; iexists l; iframe Hauth Hjust Htbl Hwt Hrest
  imodintro
  -- the commit certificate and the committed prefix
  ihave ⟨#HciH, #HcH⟩ : commitIn γ (fp' ++ esH) cH S0.term ∗
      isCommitted γ ((fp' ++ esH).take (uint.Z cH).toNat) $$ []
  · rcases Hsrc with ⟨Hbb, HcS, HtcH⟩ | HcB
    · -- from `S0`: the same base, so the same compacted prefix
      subst Hbb
      icases FullOk_unique γ S0.base fp0 fp' Hfull0 Hfull' $$ Hfp0 Hfp' with %Hfpe
      subst Hfpe
      have HsF0 : (plogTermAt base0 (fp0 ++ S0.ents) cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
      have HeqH : plogTermAt base0 (fp0 ++ esH) cH = plogTermAt base0 (fp0 ++ S0.ents) cH := by
        rw [← HtSH cH HbcH, ← HtS0 cH HbcH, HtcH]
      icases full_take_eq γ (fp0 ++ S0.ents) (fp0 ++ esH) cH HwF0 HwFH HsF0 HeqH.symm
        $$ HrF0 HrFH with %Htk
      isplitr
      · iapply commitIn_move γ (fp0 ++ S0.ents) (fp0 ++ esH) cH S0.term S0.term (Int.le_refl _)
          HwF0 HwFH HsF0 HeqH $$ HrF0 HrFH
        iapply commitIn_le γ _ S0.commit cH S0.term HwF0 HcS $$ HrF0 Hci0
      · rw [← Htk]
        iapply isCommitted_mono γ _ _ (List.take_prefix_take_left (by omega)) $$ Hc0
    · -- at the batch's base
      have HcH' : uint.Z cH ≤ uint.Z c' := by omega
      have HsF' : (plogTermAt base0 (fp' ++ es') cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
      have HsFH : (plogTermAt base0 (fp' ++ esH) cH).isSome :=
        plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _, by omega⟩
      have HeqH := HagH cH HsFH
      icases full_take_eq γ (fp' ++ es') (fp' ++ esH) cH HwF' HwFH HsF' HeqH.symm
        $$ HrF' HrFH with %Htk
      isplitr
      · iapply commitIn_move γ (fp' ++ es') (fp' ++ esH) cH S0.term S0.term (Int.le_refl _)
          HwF' HwFH HsF' HeqH $$ HrF' HrFH
        iapply commitIn_le γ _ c' cH S0.term HwF' HcH' $$ HrF' Hci'
      · rw [← Htk]
        iapply isCommitted_mono γ _ _ (List.take_prefix_take_left (i := (uint.Z cH).toNat)
          (j := (uint.Z c').toNat) (by omega)) $$ Hc'
  -- the cut state's invariants
  unfold durPers
  iexists kdH, fp'
  isplitr
  · ipureintro
    refine ⟨Hvh0, Hak0, Hcp0, Hev0, Hfull', HwfH, fun j y hj => ?_, HbcH, HcHL⟩
    rw [HagH j (by rw [hj]; rfl)] at hj
    exact Hterms' j y hj
  iframe HrH Hbo' Hfp' Hvl0 HklH HciH HcH Hinv HaiW
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (HDle.2.1 k (by have hk2 : E0.acks !! k = some u := hk; rw [hk2]; rfl))
    ihave #h0 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp0 ++ S0.ents) k.1 k.2 (bndD S0 kd0)) hk) $$ Hhs0
    ihave #h1 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp' ++ es') k.1 k.2
        (bndD ({ S0 with base := b', ents := es', commit := c' } : RaftState) kd')) hk') $$ Hhs'
    ihave #h0' := hist_mono γ _ k.1 k.2 _ _ HB0 $$ h0
    ihave #h1' := hist_mono γ _ k.1 k.2 _ _ HB' $$ h1
    iapply hist_cut γ (fp0 ++ S0.ents) (fp' ++ es') (fp' ++ esH) k.1 k.2 x _
      (by have := uint_Z_nonneg S0.base.index'; omega) HconfF HagH HnoneH $$ h0' h1'
  · iexact Hres

/-- **The durable invariants of a batch cut part way** (`RaftState.cutAt`): from those of the state
before the batch (`S0`, over the entered maps `E0`) and after it (`S'`, over its virtual maps `W`,
which extend `E0`), for a batch that keeps the term and the vote, cut where `CutOk` allows. Nothing
of the batch is minted: the cut state is over `E0`. Its log is the batch's up to the cut (below the
first new entry, the stored log's), so every history and acknowledgement of `E0` holds there: below
the cut from `S0`'s or `S'`'s, above it from the conflict at the batch's first new entry (or its
snapshot), which `CutOk` puts below every position the cut drops. -/
theorem durPers_cut (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 : DurMaps)
    (c : w64) (snap : Option SnapshotM) (es : List EntryM) (k : Nat) (W : DurMaps) :
    ↑(raftLogN γ) ⊆ E →
    CutOk S0 snap es k →
    DurLe E0 W →
    ⊢ durPers (GF := GF) γ id S0 E0 -∗
      durPers γ id (S0.next S0.term S0.vote c snap es) W -∗
      durFrags γ id E0 ={E}=∗
      durPers γ id (S0.cutAt snap es k) E0 := by
  intro HlE Hcut HDle
  obtain ⟨Hk, Hsn⟩ := Hcut
  cases snap with
  | none =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [show S0.cutAt none es 0 = S0 by simp [RaftState.cutAt]]
      iintro #Hd0 _ _
      imodintro; iexact Hd0
    have hklt : k < es.length := Hk.resolve_left hk0
    obtain ⟨e0, L, rfl⟩ : ∃ e0 L, es = e0 :: L := by
      cases es with
      | nil => simp at hklt
      | cons e0 L => exact ⟨e0, L, rfl⟩
    obtain ⟨Hx0, HxL, Hxt⟩ := Hsn hk0 e0 rfl
    have HxL' : uint.Z e0.Index' ≤ plogLastIndexZ S0.base S0.ents + 1 := by
      unfold RaftState.last at HxL; unfold plogLastIndexZ
      have := uint_Z_nonneg S0.base.index'
      have : (uint.nat S0.base.index' : Int) = uint.Z S0.base.index' := rfl
      have : (uint.nat e0.Index' : Int) = uint.Z e0.Index' := rfl
      omega
    have Htk : (e0 :: L).take k = e0 :: L.take (k - 1) := by
      cases k with
      | zero => exact absurd rfl hk0
      | succ k => rfl
    have HQlen : ((S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat).length : Int)
        = uint.Z e0.Index' - uint.Z S0.base.index' - 1 := by
      unfold plogLastIndexZ at HxL'
      rw [List.length_take]; omega
    have Hsub : uint.Z (e0.Index' - W64 1) = uint.Z e0.Index' - 1 := by
      have := uint_Z_nonneg S0.base.index'; word
    have HH : S0.cutAt none (e0 :: L) k =
        ({ S0 with
            base := S0.base,
            ents := S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++
              e0 :: L.take (k - 1),
            commit := if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
              else e0.Index' - W64 1 } : RaftState) := by
      simp only [RaftState.cutAt, hk0, ↓reduceIte, Htk, appendEnts_cons_above _ _ _ _ Hx0,
        List.head?_cons]
    have HS' : S0.next S0.term S0.vote c none (e0 :: L) =
        ({ S0 with
            base := S0.base,
            ents := S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L,
            commit := c } : RaftState) := by
      simp only [RaftState.next, appendEnts_cons_above _ _ _ _ Hx0]
    rw [HH, HS']
    have HlastH : plogLastIndexZ S0.base
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L.take (k - 1))
        = uint.Z e0.Index' + (L.take (k - 1)).length := by
      unfold plogLastIndexZ; simp only [List.length_append, List.length_cons]; push_cast; omega
    have HtermX : plogTermAt S0.base
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++ e0 :: L) e0.Index'
        = some e0.Term' :=
      plogTermAt_lookup _ _ _
        (S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat).length e0
        (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        (by push_cast; omega)
    apply durPers_cut_gen E γ id S0 E0 W _ _ _ _ _ e0.Index' HlE HDle
    · exact (List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix _ _⟩)
    · intro Hsc; split <;> omega
    · rw [HlastH]; split <;> omega
    · exact Int.le_refl _
    · exact Hx0
    · exact Int.le_of_lt Hx0
    · rw [HlastH]; omega
    · rw [HtermX]; exact Hxt
    · left
      refine ⟨rfl, by split <;> omega, ?_⟩
      have Hc : uint.Z (if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
          else e0.Index' - W64 1) ≤ uint.Z e0.Index' - 1 := by split <;> omega
      rw [plogTermAt_app_l _ _ _ _ (by unfold plogLastIndexZ; omega),
        plogTermAt_take _ _ _ _ (by omega)]
  | some sn =>
    obtain ⟨Hsb, Hst⟩ := Hsn
    have HH : S0.cutAt (some sn) es k =
        ({ S0 with
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
            commit := sn.Metadata'.Index' } : RaftState) := rfl
    have HS' : S0.next S0.term S0.vote c (some sn) es =
        ({ S0 with
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es,
            commit := c } : RaftState) := rfl
    rw [HH, HS']
    apply durPers_cut_gen E γ id S0 E0 W _ _ _ _ _ sn.Metadata'.Index' HlE HDle
    · exact appendEnts_nil_take_prefix _ _ _
    · intro _; exact Int.le_refl _
    · unfold plogLastIndexZ; simp only; omega
    · exact Int.le_of_lt Hsb
    · exact Hsb
    · exact Int.le_refl _
    · unfold plogLastIndexZ; simp only; omega
    · rw [show sn.Metadata'.Index' = (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index').index'
        from rfl, plogTermAt_base]
      exact Hst
    · right; exact Int.le_refl _

/-- `pendBatchAt` with the entered maps it was cut from named (`E`). -/
def pendBatchAtE (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W E : DurMaps) :
    IProp GF :=
  iprop(∃ γs : SlotNames, ⌜γ.reSlot !! id = some γs⌝ ∗
    (g, n) ↪[γs.2.1] SlotEnt.queued ((S', W, E) : RaftBatch) ∗
    batchOk γ id ((S', W, E) : RaftBatch))

theorem pendBatchAt_E (γ : RaftNames) (id : w64) (g n : Nat) (S' : RaftState) (W : DurMaps) :
    pendBatchAt (GF := GF) γ id g n S' W ⊣⊢ ∃ E, pendBatchAtE γ id g n S' W E := by
  unfold pendBatchAt pendBatchAtE
  constructor
  · iintro ⟨%γs, %E, %H, Hf, #Hb⟩
    iexists E, γs; iframe Hf Hb; ipureintro; exact H
  · iintro ⟨%E, %γs, %H, Hf, #Hb⟩
    iexists γs, E; iframe Hf Hb; ipureintro; exact H

/-- **Moving the durable half to a cut state of the queue's head** (the slot read, not changed):
the durable half at `S` (the state before the batch, `S0`, or an earlier cut state of it, whose
`S0`-invariants the caller keeps: `durPers γ id S0 E0`) moves to `S0.cutAt snap es k`; the batch
stays queued, and the caller gets (or keeps) `S0`'s invariants over the batch's entered maps. -/
theorem raft_cut_core (E : CoPset) (γ : RaftNames) (id : w64) (S S0 : RaftState) (g n : Nat)
    (S' : RaftState) (W E0 : DurMaps) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (k : Nat) (R : IProp GF)
    (HsE : (↑(slotN γ id) : CoPset) ⊆ E) (HlE : (↑(raftLogN γ) : CoPset) ⊆ E \ ↑(slotN γ id))
    (Hag : ∀ (γs : SlotNames) (g0 : Nat), γ.reSlot !! id = some γs →
      ⊢ R -∗ ghostVar γs.2.2 (1 : Qp).half g0 ={E \ ↑(slotN γ id)}=∗
        R ∗ ghostVar γs.2.2 (1 : Qp).half g0 ∗ ⌜g = g0⌝) :
    S' = S0.next S0.term S0.vote c snap es → CutOk S0 snap es k →
    ⊢ R -∗ ownDurGhost (GF := GF) γ id S -∗ pendBatchAtE γ id g n S' W E0 -∗ slotHeadW γ id g n -∗
      (⌜S = S0⌝ ∨ durPers γ id S0 E0) ={E}=∗
      R ∗ ownDurGhost γ id (S0.cutAt snap es k) ∗ pendBatchAtE γ id g n S' W E0 ∗
        durPers γ id S0 E0 := by
  sorry

end cut

end EtcdGrove
end Perennial
