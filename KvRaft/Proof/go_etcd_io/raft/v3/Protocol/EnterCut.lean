-- The copy for the part `KvRaft/` of `RaftNoAx/Proof/go_etcd_io/raft/v3/Protocol/EnterCut.lean` (etc/copy-part.py; rerun it, do not edit).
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

public import KvRaft.Proof.go_etcd_io.raft.v3.Protocol.Enter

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

/-- (W1-B merge, 2026-11-30) **A campaign record survives the cut**: a common prefix `F0` of two
full logs that differ at `x` is a prefix of any prefix of the second reaching `x`. -/
theorem camp_cut_prefix {F0 A0 A' AH : List EntryM} {x : w64} :
    F0 <+: A0 → F0 <+: A' → AH <+: A' → uint.Z x ≤ plogLastIndexZ base0 AH →
    plogTermAt base0 A0 x ≠ plogTermAt base0 A' x → F0 <+: AH := by
  intro h0 h' hH hx hconf
  by_cases hl : F0.length ≤ AH.length
  · exact List.prefix_of_prefix_length_le h' hH hl
  · exfalso
    have hs : (plogTermAt base0 F0 x).isSome := plogTermAt_in_range _ _ _
      ⟨by rw [base0_index]; exact uint_Z_nonneg _, by unfold plogLastIndexZ at hx ⊢; omega⟩
    exact hconf (by rw [plogTermAt_prefix _ _ _ x h0 hs, plogTermAt_prefix _ _ _ x h' hs])


/-! ### The pending vote of a cut that writes the term and the vote (2026-11-30, S0) -/

/-- A pending list's campaign records, in order. -/
def campsOf (π : List Prom) : List Prom :=
  π.filter (fun p => match p with | .camp _ _ _ => true | .close _ => true | _ => false)

theorem campsOf_cons_camp (T : w64) (F : List EntryM) (k : w64) (π : List Prom) :
    campsOf (.camp T F k :: π) = .camp T F k :: campsOf π := by
  simp [campsOf, List.filter_cons]

theorem campsOf_cons_close (T : w64) (π : List Prom) :
    campsOf (.close T :: π) = .close T :: campsOf π := by
  simp [campsOf, List.filter_cons]

theorem campsOf_cons_ack (T i : w64) (π : List Prom) : campsOf (.ack T i :: π) = campsOf π := by
  simp [campsOf, List.filter_cons]

theorem campsOf_cons_vote (T c : w64) (d : Bool) (Fv : List EntryM) (π : List Prom) :
    campsOf (.vote T c d Fv :: π) = campsOf π := by
  simp [campsOf, List.filter_cons]

theorem campsOf_noAck (π : List Prom) : ∀ p ∈ campsOf π, p.isAck = false := by
  intro p hp
  have := (List.mem_filter.mp hp).2
  cases p <;> simp_all [Prom.isAck]

/-- Entering a list's campaign records, after maps with the same campaign records: the other maps
kept, the campaign records the list's. -/
theorem virt_campsOf : ∀ (π : List Prom) (W W2 : DurMaps), W2.camps = W.camps →
    (virt W2 (campsOf π)).voted = W2.voted ∧ (virt W2 (campsOf π)).acks = W2.acks ∧
    (virt W2 (campsOf π)).vlogs = W2.vlogs ∧ (virt W2 (campsOf π)).evs = W2.evs ∧
    (virt W2 (campsOf π)).camps = (virt W π).camps
  | [], W, W2, h => by
    rw [show campsOf [] = [] from rfl, virt_nil, virt_nil]; exact ⟨rfl, rfl, rfl, rfl, h⟩
  | p :: π, W, W2, h => by
    cases p with
    | camp T F k =>
      rw [campsOf_cons_camp, virt_cons, virt_cons]
      have := virt_campsOf π (W.add (.camp T F k)) (W2.add (.camp T F k))
        (by simp only [DurMaps.add]; rw [h])
      exact this
    | close T =>
      rw [campsOf_cons_close, virt_cons, virt_cons]
      exact virt_campsOf π (W.add (.close T)) (W2.add (.close T)) (by simp only [DurMaps.add]; rw [h])
    | ack T i =>
      rw [campsOf_cons_ack, virt_cons]
      exact virt_campsOf π (W.add (.ack T i)) W2 h
    | vote T c d Fv =>
      rw [campsOf_cons_vote, virt_cons]
      exact virt_campsOf π (W.add (.vote T c d Fv)) W2 h

/-- A justification across maps with the same campaign records and fewer acknowledgements (what a
vote's justification reads of the acknowledgements: their histories in its log). -/
theorem promJust_sub (γ : RaftNames) (id : w64) (W1 W2 : DurMaps) (p : Prom) :
    W1.camps = W2.camps → (∀ k, (W2.acks !! k).isSome → (W1.acks !! k).isSome) →
    promJust (GF := GF) γ id W1 p ⊢ promJust γ id W2 p := by
  intro Hc Ha
  cases p with
  | camp T F k => unfold promJust campFrags; rw [← Hc]; simp only [promNeed]; exact .rfl
  | ack T i => unfold promJust campFrags; rw [← Hc]; simp only [promNeed]; exact .rfl
  | close T => unfold promJust campFrags; rw [← Hc]; simp only [promNeed]; exact .rfl
  | vote T c d Fv =>
    unfold promJust campFrags; rw [← Hc]; simp only [promNeed]
    iintro #H
    imodintro
    iintro #Hcs
    ihave #Hn := H $$ Hcs
    icases Hn with ⟨%Fc, #H1, #H2, %H3, #H4, #H5, #H6⟩
    iexists Fc
    iframe H1 H2 H4 H5
    isplitr; · ipureintro; exact H3
    iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (Ha k (Option.isSome_iff_exists.mpr ⟨u, hk⟩))
    iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      iprop(∀ (_ : uint.Z k.1 < uint.Z T), hist (GF := GF) γ Fv k.1 k.2 (vbnd T d))) hk') $$ H6

/-- The justifications of a list's campaign records, after maps with the same campaign records and
fewer acknowledgements. -/
theorem promsJust_campsOf (γ : RaftNames) (id : w64) : ∀ (π : List Prom) (W W2 : DurMaps),
    W2.camps = W.camps → (∀ k, (W2.acks !! k).isSome → (W.acks !! k).isSome) →
    promsJust (GF := GF) γ id W π ⊢ promsJust γ id W2 (campsOf π)
  | [], W, W2, _, _ => by
    simp only [campsOf, List.filter_nil]
    iintro -; unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
  | p :: π, W, W2, hc, ha => by
    iintro #H
    icases (promsJust_cons γ id W p π).1 $$ H with ⟨#H1, #H2⟩
    cases p with
    | camp T F k =>
      rw [campsOf_cons_camp]
      iapply (promsJust_cons γ id W2 _ _).2
      isplitr
      · iapply promJust_sub γ id W W2 _ hc.symm ha $$ H1
      iapply promsJust_campsOf γ id π (W.add (.camp T F k)) (W2.add (.camp T F k))
        (by simp only [DurMaps.add]; rw [hc]) ha $$ H2
    | close T =>
      rw [campsOf_cons_close]
      iapply (promsJust_cons γ id W2 _ _).2
      isplitr
      · iapply promJust_sub γ id W W2 _ hc.symm ha $$ H1
      iapply promsJust_campsOf γ id π (W.add (.close T)) (W2.add (.close T))
        (by simp only [DurMaps.add]; rw [hc]) ha $$ H2
    | ack T i =>
      rw [campsOf_cons_ack]
      iapply promsJust_campsOf γ id π (W.add (.ack T i)) W2 hc
        (fun k hk => by
          show ((<[(T, i) := ()]> W.acks) !! k).isSome
          by_cases e : (T, i) = k
          · rw [e, GMap.lookup_insert_eq]; rfl
          · rw [GMap.lookup_insert_ne _ _ e]; exact ha k hk) $$ H2
    | vote T c d Fv =>
      rw [campsOf_cons_vote]
      iapply promsJust_campsOf γ id π (W.add (.vote T c d Fv)) W2 hc ha $$ H2

/-- A list's campaign records are fresh after maps with the same campaign records. -/
theorem PromsFresh_campsOf : ∀ (π : List Prom) (W W2 : DurMaps), W2.camps = W.camps →
    PromsFresh W π → PromsFresh W2 (campsOf π)
  | [], _, W2, _, _ => by simp only [campsOf, List.filter_nil]; exact PromsFresh_nil W2
  | p :: π, W, W2, hc, H => by
    rw [PromsFresh_cons] at H
    obtain ⟨H1, H2⟩ := H
    cases p with
    | camp T F k =>
      rw [campsOf_cons_camp, PromsFresh_cons]
      refine ⟨?_, PromsFresh_campsOf π (W.add (.camp T F k)) (W2.add (.camp T F k))
        (by simp only [DurMaps.add]; rw [hc]) H2⟩
      show W2.camps !! T = none
      rw [hc]; exact H1
    | close T =>
      rw [campsOf_cons_close, PromsFresh_cons]
      refine ⟨?_, PromsFresh_campsOf π (W.add (.close T)) (W2.add (.close T))
        (by simp only [DurMaps.add]; rw [hc]) H2⟩
      show W2.camps !! T = none
      rw [hc]; exact H1
    | ack T i =>
      rw [campsOf_cons_ack]; exact PromsFresh_campsOf π (W.add (.ack T i)) W2 hc H2
    | vote T c d Fv =>
      rw [campsOf_cons_vote]; exact PromsFresh_campsOf π (W.add (.vote T c d Fv)) W2 hc H2

/-- A fresh list's prefix is fresh, and its rest after it. -/
theorem PromsFresh_append : ∀ (l1 l2 : List Prom) (W : DurMaps),
    PromsFresh W (l1 ++ l2) → PromsFresh W l1 ∧ PromsFresh (virt W l1) l2
  | [], l2, W, H => ⟨PromsFresh_nil W, by rw [virt_nil]; exact H⟩
  | p :: l1, l2, W, H => by
    rw [List.cons_append, PromsFresh_cons] at H
    obtain ⟨H1, H2⟩ := H
    obtain ⟨A, B⟩ := PromsFresh_append l1 l2 (W.add p) H2
    exact ⟨(PromsFresh_cons W p l1).2 ⟨H1, A⟩, by rw [virt_cons]; exact B⟩

/-- **The vote of a fresh list** at a term the maps before it have none: the list's promise there. -/
theorem virt_vote_found : ∀ (π : List Prom) (W : DurMaps) (T c : w64), PromsFresh W π →
    W.voted !! T = none → (virt W π).voted !! T = some c →
    ∃ (kv : Nat) (d : Bool) (Fv : List EntryM), π[kv]? = some (Prom.vote T c d Fv)
  | [], W, T, c, _, h0, h => by rw [virt_nil, h0] at h; cases h
  | p :: π, W, T, c, H, h0, h => by
    rw [PromsFresh_cons] at H
    obtain ⟨H1, H2⟩ := H
    rw [virt_cons] at h
    by_cases hp : ∃ c' d' Fv', p = .vote T c' d' Fv'
    · obtain ⟨c', d', Fv', rfl⟩ := hp
      have h1 : (W.add (.vote T c' d' Fv')).voted !! T = some c' := by
        show (<[T := c']> W.voted) !! T = some c'
        exact GMap.lookup_insert_eq _ _ _
      have h2 := (DurLe_virt _ π H2).1 T c' h1
      rw [h] at h2; cases h2
      exact ⟨0, d', Fv', rfl⟩
    · have h1 : (W.add p).voted !! T = none := by
        cases p with
        | vote T' c' d' Fv' =>
          show (<[T' := c']> W.voted) !! T = none
          have hT : T' ≠ T := fun e => hp ⟨c', d', Fv', by rw [e]⟩
          rw [GMap.lookup_insert_ne _ _ hT]; exact h0
        | ack _ _ => exact h0
        | camp _ _ _ => exact h0
        | close _ => exact h0
      obtain ⟨kv, d, Fv, hk⟩ := virt_vote_found π (W.add p) T c H2 h1 h
      exact ⟨kv + 1, d, Fv, by simpa using hk⟩

/-- The vote-time logs' clause of `durPers` at a term `T` (its maps' vote-time logs, with the
histories of their earlier acknowledgements). -/
def vlogsD (γ : RaftNames) (M : GMap Nat ((w64 × Bool) × List EntryM)) (A : GMap (w64 × w64) Unit)
    (T : w64) : IProp GF :=
  iprop([∗map] x ∈ M, ⌜uint.Z x.1.1 ≤ uint.Z T⌝ ∗
    [∗map] k ↦ _u ∈ A, ∀ (_ : uint.Z k.1 < uint.Z x.1.1), hist γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2))

instance vlogsD_persistent (γ : RaftNames) (M : GMap Nat ((w64 × Bool) × List EntryM))
    (A : GMap (w64 × w64) Unit) (T : w64) : Persistent (vlogsD (GF := GF) γ M A T) := by
  unfold vlogsD; infer_instance

/-- The vote-time logs' clause for fewer logs and acknowledgements, at a later term. -/
theorem vlogsD_sub (γ : RaftNames) (M1 M2 : GMap Nat ((w64 × Bool) × List EntryM))
    (A1 A2 : GMap (w64 × w64) Unit) (T T' : w64) :
    (∀ n x, M2 !! n = some x → ∃ n', M1 !! n' = some x) →
    (∀ k, (A2 !! k).isSome → (A1 !! k).isSome) →
    uint.Z T ≤ uint.Z T' → vlogsD (GF := GF) γ M1 A1 T ⊢ vlogsD γ M2 A2 T' := by
  intro HM HA HT
  unfold vlogsD
  iintro #H
  iapply BigSepM.bigSepM_forall.2
  iintro %n %x %hx
  obtain ⟨n', hn'⟩ := HM n x hx
  icases (BigSepM.bigSepM_lookup (Φ := fun (_ : Nat) (x : (w64 × Bool) × List EntryM) =>
      iprop(⌜uint.Z x.1.1 ≤ uint.Z T⌝ ∗ [∗map] k ↦ _u ∈ A1, ∀ (_ : uint.Z k.1 < uint.Z x.1.1),
        hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2))) hn') $$ H with ⟨%Hx, #Hh⟩
  isplitr; · ipureintro; omega
  iapply BigSepM.bigSepM_forall.2
  iintro %k %u %hk
  obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (HA k (Option.isSome_iff_exists.mpr ⟨u, hk⟩))
  iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
    iprop(∀ (_ : uint.Z k.1 < uint.Z x.1.1), hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2))) hk')
    $$ Hh

/-- Justifications of a concatenation. -/
theorem promsJust_append (γ : RaftNames) (id : w64) : ∀ (l1 l2 : List Prom) (W : DurMaps),
    promsJust (GF := GF) γ id W (l1 ++ l2) ⊣⊢ promsJust γ id W l1 ∗ promsJust γ id (virt W l1) l2
  | [], l2, W => by
    rw [List.nil_append, virt_nil]
    constructor
    · iintro #H; isplitr; · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
      iexact H
    · iintro ⟨-, #H⟩; iexact H
  | p :: l1, l2, W => by
    rw [List.cons_append, virt_cons]
    constructor
    · iintro #H
      icases (promsJust_cons γ id W p (l1 ++ l2)).1 $$ H with ⟨#H1, #H2⟩
      icases (promsJust_append γ id l1 l2 (W.add p)).1 $$ H2 with ⟨#H3, #H4⟩
      iframe H4
      iapply (promsJust_cons γ id W p l1).2; iframe H1 H3
    · iintro ⟨#H1, #H2⟩
      icases (promsJust_cons γ id W p l1).1 $$ H1 with ⟨#H3, #H4⟩
      iapply (promsJust_cons γ id W p (l1 ++ l2)).2
      iframe H3
      iapply (promsJust_append γ id l1 l2 (W.add p)).2; iframe H4 H2

/-- Entering promises with no acknowledgement keeps the acknowledgements. -/
theorem virt_noAck_acks : ∀ (W : DurMaps) (π : List Prom), (∀ p ∈ π, p.isAck = false) →
    (virt W π).acks = W.acks
  | W, [], _ => by rw [virt_nil]
  | W, p :: π, H => by
    rw [virt_cons, virt_noAck_acks (W.add p) π (fun q hq => H q (List.mem_cons_of_mem _ hq))]
    have := H p (List.mem_cons_self ..)
    cases p with
    | ack _ _ => simp [Prom.isAck] at this
    | vote _ _ _ _ => rfl
    | camp _ _ _ => rfl
    | close _ => rfl
/-- `klOkD` across a vote taken at the same term (a durable known leader's `id ∉ q` is needed only
without a vote). -/
theorem klOkD_vote (γ : RaftNames) (id : w64) (S S2 : RaftState) (kd : Option w64) :
    S.term = S2.term → (S2.vote = W64 0 → S.vote = W64 0) →
    ⊢ klOkD (GF := GF) γ id S kd -∗ klOkD γ id S2 kd := by
  intro h1 h2
  cases kd with
  | none => simp only [klOkD]; iintro H; iexact H
  | some l =>
    simp only [klOkD]
    iintro ⟨%q, #Hw, %Hq⟩
    iexists q
    rw [← h1]; iframe Hw
    ipureintro; intro hv; exact Hq (h2 hv)

/-- **`durPers_cut`, generic** (2026-11-29, #66 landing point A; 2026-11-30, S0: at the batch's
term `T1` and vote `V1`, over target maps `Y`): the cut state
`{S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH}` over the maps `Y`, its log a
prefix of the batch's `(b', es')` reaching a conflict `x` with `S0`'s log, its commit certified by
`S0` (same base, at or below `S0.commit`, agreeing there) or at the batch's base; from `S0`'s
invariants over maps `X0` with `Y`'s acknowledgements, and the batch's over `W`, which holds them.
`Y`'s own facts (vote history, campaign records, events, vote-time logs, the acknowledgements'
leaders) are given. -/
theorem durPers_cut_gen (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (X0 Y W : DurMaps)
    (T1 V1 : w64) (b' : entryID) (es' esH : List EntryM) (c' cH x : w64) :
    ↑(raftLogN γ) ⊆ E → X0.acks = Y.acks → (∀ k, (Y.acks !! k).isSome → (W.acks !! k).isSome) →
    DurTVLe S0 T1 V1 →
    VoteHistOkD Y.voted ({ S0 with term := T1, vote := V1 } : RaftState) →
    (∀ T, (Y.camps !! T).isSome → uint.Z T ≤ uint.Z T1) → EvsOk T1 Y →
    ((T1 = S0.term ∧ ((X0.camps !! T1).isSome → (Y.camps !! T1).isSome)) ∨
      (Y.camps !! T1).isSome) →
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
    ⊢ durPers (GF := GF) γ id S0 X0 -∗
      durPers γ id ({ S0 with term := T1, vote := V1, base := b', ents := es', commit := c' } : RaftState) W -∗
      (⌜(T1 = S0.term ∧ ((X0.camps !! T1).isSome ∨ uint.Z T1 = 0 → ∀ F0 k, Y.camps !! T1 = some (F0, k) →
          X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k))) ∨
        (∀ F0 k, Y.camps !! T1 = some (F0, k) → F0 = [])⌝ ∨ noLead γ id T1) -∗
      ([∗map] k ↦ _u ∈ Y.acks, ackInF γ k.1 k.2) -∗
      vlogsD γ Y.vlogs Y.acks T1 ={E}=∗
      durPers γ id ({ S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH } : RaftState) Y := by
  intro HlE HXY HYW HTV HvhY HcpY HevY HclY Hpre HbcH HcHL Hb0 Hx0 Hxb HxL Hconf Hsrc
  iintro #Hd0 #Hd' #Hlk #HaiY #HvlY
  iunfold vlogsD at HvlY
  iunfold durPers at Hd0 Hd'
  icases Hd0 with ⟨%kd0, %fp0, %Hp0, #HrS0, -, #Hfp0, -, #Hhs0, #Hkl0, #Hag0, #Hci0, #Hc0,
    #Hinv, -, #Hcl0, #Hst0⟩
  icases Hd' with ⟨%kd', %fp', %Hp', #HrS', #Hbo', #Hfp', -, #Hhs', #Hkl', #Hag', #Hci', #Hc',
    -, -, #Hcl', -⟩
  obtain ⟨-, Hak0, -, -, Hfull0, Hwf0, -, HsC0, HcL0⟩ := Hp0
  replace HbcH := HbcH HsC0
  obtain ⟨-, -, -, -, Hfull', Hwf', Hterms', HsC', HcL'⟩ := Hp'
  replace Hfull' : FullOk b' fp' := Hfull'
  replace Hwf' : PlogWf b' es' := Hwf'
  replace Hterms' : ∀ (j y : w64), plogTermAt base0 (fp' ++ es') j = some y →
      uint.Z y ≤ uint.Z T1 := Hterms'
  replace HsC' : uint.Z b'.index' ≤ uint.Z c' := HsC'
  replace HcL' : uint.Z c' ≤ plogLastIndexZ b' es' := HcL'
  have HT01 : uint.Z S0.term ≤ uint.Z T1 := HTV.1
  -- the acknowledgements' keys: `X0`'s, at most `S0.term`
  have HakY : ∀ k, (Y.acks !! k).isSome → uint.Z k.1 ≤ uint.Z S0.term := by
    intro k hk; rw [← HXY] at hk; exact Hak0 k hk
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
  -- the known leader and the bound: `S0`'s at the same term, else the batch's
  obtain ⟨kdH, HkdH, HB0, HB'⟩ : ∃ kdH : Option w64,
      ((kdH = kd0 ∧ T1 = S0.term) ∨ kdH = kd') ∧
      bndD S0 kd0 ≤
        bndD ({ S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH } : RaftState) kdH ∧
      bndD ({ S0 with term := T1, vote := V1, base := b', ents := es', commit := c' } : RaftState) kd' ≤
        bndD ({ S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH } : RaftState) kdH := by
    by_cases HTT : T1 = S0.term
    · cases kd0 with
      | some l => exact ⟨some l, .inl ⟨rfl, HTT⟩, by simp only [bndD]; rw [HTT]; omega,
          by cases kd' <;> simp only [bndD] <;> omega⟩
      | none => exact ⟨kd', .inr rfl, by cases kd' <;> simp only [bndD] <;> rw [HTT] <;> omega,
          by cases kd' <;> simp only [bndD] <;> omega⟩
    · have Hlt : uint.Z S0.term < uint.Z T1 := by
        rcases Int.lt_or_eq_of_le HT01 with h | h
        · exact h
        · exact absurd (uint_Z_inj.mp h).symm HTT
      exact ⟨kd', .inr rfl, by cases kd0 <;> cases kd' <;> simp only [bndD] <;> omega,
        by cases kd' <;> simp only [bndD] <;> omega⟩
  ihave #HklH : klOkD γ id
      ({ S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH } : RaftState) kdH $$ []
  · rcases HkdH with ⟨rfl, HTT⟩ | rfl
    · iapply klOkD_vote γ id S0 _ _ HTT.symm
        (fun hv => by
          rcases HTV.2 HTT.symm with h | h
          · exact h
          · exact h.trans hv) $$ Hkl0
    · iapply klOkD_congr γ id
        ({ S0 with term := T1, vote := V1, base := b', ents := es', commit := c' } : RaftState)
        ({ S0 with term := T1, vote := V1, base := b', ents := esH, commit := cH } : RaftState) _ rfl rfl
        $$ Hkl'
  -- the acknowledgements' agreement: at a later term vacuous, at the same term by the vote table
  ihave Hres' : |={E}=> iprop([∗map] k ↦ _u ∈ Y.acks, iprop(∀ (_ : (k : w64 × w64).1 = T1 ∧
      uint.Z cH < uint.Z (k : w64 × w64).2), ackAgree (GF := GF) γ b' esH k.1 k.2)) $$ []
  · by_cases HTT : T1 = S0.term
    · subst HTT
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
          Y.acks (fun k _ => cut_ack_one γ S0 (fp0 ++ S0.ents) (fp' ++ es') b' es' esH c' cH x k
            HwF0 HwF' (by rw [← HlS0]; exact HcL0) HsC0 HtS0 HlS0 (by rw [← HlS']; exact HcL') HsC'
            HtS' HlS' Hpre HbcH Hb0 HxL HconfF)
          $$ [Htbl] with ⟨⟨Htbl, -⟩, #Hres⟩
      · iframe Htbl HrF0 Hci0 HrF' Hci'
        iapply BigSepM.bigSepM_forall.2
        iintro %k %u %hk
        have hkX : (X0.acks !! k) = some u := by rw [HXY]; exact hk
        obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (HYW k (Option.isSome_iff_exists.mpr ⟨u, hk⟩))
        isplitr
        · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
            iprop(∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
              ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2)) hkX) $$ Hag0
        isplitr
        · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
            ackInF (GF := GF) γ k.1 k.2) hk) $$ HaiY
        · iapply (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
            iprop(∀ (_ : k.1 = S0.term ∧ uint.Z c' < uint.Z k.2),
              ackAgree (GF := GF) γ b' es' k.1 k.2)) hk') $$ Hag'
      imod Hclose $$ [Hauth Hjust Htbl Hwt Hrest] with -
      · inext; unfold raftLogInvBody; iexists l; iframe Hauth Hjust Htbl Hwt Hrest
      imodintro; iexact Hres
    · imodintro
      iapply BigSepM.bigSepM_forall.2
      iintro %k %u %hk %Hk
      exfalso
      have Hk1 : k.1 = T1 := Hk.1
      have h1 := HakY k (Option.isSome_iff_exists.mpr ⟨u, hk⟩)
      rw [Hk1] at h1
      exact HTT (uint_Z_inj.mp (by omega))
  imod Hres' with #Hres
  imodintro
  -- the commit certificate and the committed prefix
  ihave ⟨#HciH, #HcH⟩ : commitIn γ (fp' ++ esH) cH T1 ∗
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
      · iapply commitIn_move γ (fp0 ++ S0.ents) (fp0 ++ esH) cH S0.term T1 HT01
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
      · iapply commitIn_move γ (fp' ++ es') (fp' ++ esH) cH T1 T1 (Int.le_refl _)
          HwF' HwFH HsF' HeqH $$ HrF' HrFH
        iapply commitIn_le γ _ c' cH T1 HwF' HcH' $$ HrF' Hci'
      · rw [← Htk]
        iapply isCommitted_mono γ _ _ (List.take_prefix_take_left (i := (uint.Z cH).toNat)
          (j := (uint.Z c').toNat) (by omega)) $$ Hc'
  -- the cut state's invariants
  unfold durPers
  iexists kdH, fp'
  isplitr
  · ipureintro
    refine ⟨⟨HvhY.1, HvhY.2⟩, fun k hk => Int.le_trans (HakY k hk) HT01, HcpY, HevY, Hfull', HwfH,
      fun j y hj => ?_, HbcH, HcHL⟩
    rw [HagH j (by rw [hj]; rfl)] at hj
    exact Hterms' j y hj
  iframe HrH Hbo' Hfp' HvlY HklH HciH HcH Hinv
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    have hkX : (X0.acks !! k) = some u := by rw [HXY]; exact hk
    obtain ⟨u', hk'⟩ := Option.isSome_iff_exists.mp (HYW k (Option.isSome_iff_exists.mpr ⟨u, hk⟩))
    ihave #h0 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp0 ++ S0.ents) k.1 k.2 (bndD S0 kd0)) hkX) $$ Hhs0
    ihave #h1 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp' ++ es') k.1 k.2
        (bndD ({ S0 with term := T1, vote := V1, base := b', ents := es', commit := c' } : RaftState)
          kd')) hk') $$ Hhs'
    ihave #h0' := hist_mono γ _ k.1 k.2 _ _ HB0 $$ h0
    ihave #h1' := hist_mono γ _ k.1 k.2 _ _ HB' $$ h1
    iapply hist_cut γ (fp0 ++ S0.ents) (fp' ++ es') (fp' ++ esH) k.1 k.2 x _
      (by have := uint_Z_nonneg S0.base.index'; omega) HconfF HagH HnoneH $$ h0' h1'
  isplitr; · iexact Hres
  isplitr; · imodintro; iintro -; iexact HaiY
  -- the campaign link of the (same) term over the cut log: `S0`'s record, the batch's too
  isplitr
  · icases Hlk with (%HlkY | #HnL)
    rotate_left
    · unfold campLink; iright; iexact HnL
    rcases HlkY with ⟨HTT, HlkY⟩ | Hnil
    rotate_left
    · unfold campLink; ileft; ipureintro; intro F0 k Hk; rw [Hnil F0 k Hk]; exact List.nil_prefix
    iunfold campSet at Hst0
    unfold campLink
    icases Hst0 with (%Hs0 | #Hn0)
    · have HlkY' := HlkY (by rw [HTT]; exact Hs0.symm)
      icases Hcl0 with (%Hl0 | Hl0)
      · icases Hcl' with (%Hl' | Hl')
        · ileft; ipureintro; intro F0 k Hk
          obtain ⟨HkX, HkW⟩ := HlkY' F0 k Hk
          rw [HTT] at HkX
          exact camp_cut_prefix (Hl0 F0 k HkX) (Hl' F0 k HkW) HpreF
            (by rw [← HlSH]; exact HxL) HconfF
        · iright; iexact Hl'
      · iright; rw [HTT]; iexact Hl0
    · iright; rw [HTT]; iexact Hn0
  · rcases HclY with ⟨HTT, HclY⟩ | Hs
    · iapply campSet_mono γ id X0.camps Y.camps T1 HclY
      rw [HTT]; iexact Hst0
    · iapply campSet_intro γ id Y.camps T1 (.inr Hs)

/-- (2026-11-30, S0) **The durable invariants at a later term and vote, the log kept** (#67's
term-first order, before any entry: the hard state written first): `S0`'s state at the batch's
term `T1` and vote `V1`, over the maps `Y` (`S0`'s acknowledgements; their own facts given), from
`S0`'s invariants over `X0` and the batch's (`kd'`, the batch's known leader, at a later term). -/
theorem durPers_raise (γ : RaftNames) (id : w64) (S0 S' : RaftState) (X0 Y W : DurMaps) (T1 V1 : w64) :
    X0.acks = Y.acks → DurTVLe S0 T1 V1 → S'.term = T1 → S'.vote = V1 →
    VoteHistOkD Y.voted ({ S0 with term := T1, vote := V1 } : RaftState) →
    (∀ T, (Y.camps !! T).isSome → uint.Z T ≤ uint.Z T1) → EvsOk T1 Y →
    ((T1 = S0.term ∧ ((X0.camps !! T1).isSome → (Y.camps !! T1).isSome)) ∨
      (Y.camps !! T1).isSome) →
    ⊢ durPers (GF := GF) γ id S0 X0 -∗ durPers γ id S' W -∗
      (⌜(T1 = S0.term ∧ ((X0.camps !! T1).isSome ∨ uint.Z T1 = 0 → ∀ F0 k, Y.camps !! T1 = some (F0, k) →
          X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k))) ∨
        (∀ F0 k, Y.camps !! T1 = some (F0, k) → F0 = [])⌝ ∨ noLead γ id T1) -∗
      ([∗map] k ↦ _u ∈ Y.acks, ackInF γ k.1 k.2) -∗
      vlogsD γ Y.vlogs Y.acks T1 -∗
      durPers γ id ({ S0 with term := T1, vote := V1 } : RaftState) Y := by
  intro HXY HTV Ht' Hv' HvhY HcpY HevY HclY
  iintro #Hd0 #Hd' #Hlk #HaiY #HvlY
  iunfold vlogsD at HvlY
  iunfold durPers at Hd0 Hd'
  icases Hd0 with ⟨%kd0, %fp0, %Hp0, #HrS0, #Hbo0, #Hfp0, -, #Hhs0, #Hkl0, #Hag0, #Hci0, #Hc0,
    #Hinv, -, #Hcl0, #Hst0⟩
  icases Hd' with ⟨%kd', %fp', -, -, -, -, -, -, #Hkl', -⟩
  obtain ⟨-, Hak0, -, -, Hfull0, Hwf0, Hterms0, HsC0, HcL0⟩ := Hp0
  have HT01 : uint.Z S0.term ≤ uint.Z T1 := HTV.1
  have HakY : ∀ k, (Y.acks !! k).isSome → uint.Z k.1 ≤ uint.Z S0.term := by
    intro k hk; rw [← HXY] at hk; exact Hak0 k hk
  have HwF0 : PlogWf base0 (fp0 ++ S0.ents) := full_wf _ _ _ Hfull0 Hwf0
  ihave #HrF0 := logRecs_full γ S0.base fp0 S0.ents Hfull0 $$ Hfp0 HrS0
  -- the known leader: `S0`'s at the same term, else the batch's
  obtain ⟨kdH, HkdH, HB0⟩ : ∃ kdH : Option w64, ((kdH = kd0 ∧ T1 = S0.term) ∨ kdH = kd') ∧
      bndD S0 kd0 ≤ bndD ({ S0 with term := T1, vote := V1 } : RaftState) kdH := by
    by_cases HTT : T1 = S0.term
    · exact ⟨kd0, .inl ⟨rfl, HTT⟩, by cases kd0 <;> simp only [bndD] <;> rw [HTT] <;> omega⟩
    · have Hlt : uint.Z S0.term < uint.Z T1 := by
        rcases Int.lt_or_eq_of_le HT01 with h | h
        · exact h
        · exact absurd (uint_Z_inj.mp h).symm HTT
      exact ⟨kd', .inr rfl, by cases kd0 <;> cases kd' <;> simp only [bndD] <;> omega⟩
  ihave #HklH : klOkD γ id ({ S0 with term := T1, vote := V1 } : RaftState) kdH $$ []
  · rcases HkdH with ⟨rfl, HTT⟩ | rfl
    · iapply klOkD_vote γ id S0 _ _ HTT.symm
        (fun hv => by
          rcases HTV.2 HTT.symm with h | h
          · exact h
          · exact h.trans hv) $$ Hkl0
    · iapply klOkD_congr γ id S' ({ S0 with term := T1, vote := V1 } : RaftState) _ Ht' Hv' $$ Hkl'
  unfold durPers
  iexists kdH, fp0
  isplitr
  · ipureintro
    exact ⟨⟨HvhY.1, HvhY.2⟩, fun k hk => Int.le_trans (HakY k hk) HT01, HcpY, HevY, Hfull0, Hwf0,
      fun j y hj => Int.le_trans (Hterms0 j y hj) HT01, HsC0, HcL0⟩
  iframe HrS0 Hbo0 Hfp0 HvlY HklH Hinv
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk
    have hkX : (X0.acks !! k) = some u := by rw [HXY]; exact hk
    ihave #h0 := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      hist (GF := GF) γ (fp0 ++ S0.ents) k.1 k.2 (bndD S0 kd0)) hkX) $$ Hhs0
    iapply hist_mono γ _ k.1 k.2 _ _ HB0 $$ h0
  isplitr
  · iapply BigSepM.bigSepM_forall.2
    iintro %k %u %hk %Hk
    have Hk1 : k.1 = T1 := Hk.1
    have Hk2 : uint.Z S0.commit < uint.Z k.2 := Hk.2
    have hkX : (X0.acks !! k) = some u := by rw [HXY]; exact hk
    have HTT : T1 = S0.term := by
      have h1 := HakY k (Option.isSome_iff_exists.mpr ⟨u, hk⟩)
      rw [Hk1] at h1
      exact uint_Z_inj.mp (by omega)
    ihave #Ha := (BigSepM.bigSepM_lookup (Φ := fun (k : w64 × w64) (_ : Unit) =>
      iprop(∀ (_ : k.1 = S0.term ∧ uint.Z S0.commit < uint.Z k.2),
        ackAgree (GF := GF) γ S0.base S0.ents k.1 k.2)) hkX) $$ Hag0
    iapply Ha $$ %(And.intro (Hk1.trans HTT) Hk2)
  isplitr
  · iapply commitIn_move γ (fp0 ++ S0.ents) (fp0 ++ S0.ents) S0.commit S0.term T1 HT01 HwF0 HwF0
      (plogTermAt_in_range _ _ _ ⟨by rw [base0_index]; exact uint_Z_nonneg _,
        by rw [full_last_index _ _ _ Hfull0]; exact HcL0⟩) rfl $$ HrF0 HrF0 Hci0
  isplitr; · iexact Hc0
  isplitr; · imodintro; iintro -; iexact HaiY
  isplitr
  · icases Hlk with (%HlkY | #HnL)
    rotate_left
    · unfold campLink; iright; iexact HnL
    rcases HlkY with ⟨HTT, HlkY⟩ | Hnil
    rotate_left
    · unfold campLink; ileft; ipureintro; intro F0 k Hk; rw [Hnil F0 k Hk]; exact List.nil_prefix
    iunfold campSet at Hst0
    unfold campLink
    icases Hst0 with (%Hs0 | #Hn0)
    · have HlkY' := HlkY (by rw [HTT]; exact Hs0.symm)
      icases Hcl0 with (%Hl0 | Hl0)
      · ileft; ipureintro; intro F0 k Hk
        have HkX := (HlkY' F0 k Hk).1
        rw [HTT] at HkX
        exact Hl0 F0 k HkX
      · iright; rw [HTT]; iexact Hl0
    · iright; rw [HTT]; iexact Hn0
  · rcases HclY with ⟨HTT, HclY⟩ | Hs
    · iapply campSet_mono γ id X0.camps Y.camps T1 HclY
      rw [HTT]; iexact Hst0
    · iapply campSet_intro γ id Y.camps T1 (.inr Hs)

/-- (2026-11-30, S0) **The durable invariants of a batch cut part way, at its term and vote**
(`RaftState.cutAtTV`): the batch's snapshot (`snap'`: the batch's, or none at a point before any
entry) and first `k` entries, at the batch's term `T1` and vote `V1`, over the maps `Y` (`S0`'s
acknowledgements, held by the batch's maps `W`; `Y`'s own facts given), from `S0`'s invariants over
`X0` and the batch's. Its log is the batch's up to the cut (below the first new entry, the stored
log's), so every acknowledgement's history holds there: below the cut from `S0`'s or the batch's,
above it from the conflict at the batch's first new entry (or its snapshot), which `CutOk` puts
below every position the cut drops; with no entry and no snapshot written, `S0`'s log
(`durPers_raise`). At A (`T1`, `V1` `S0`'s; `X0 = Y` the entered maps), the cut of a batch that
keeps the term and the vote. -/
theorem durPers_cutY (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (X0 Y W : DurMaps)
    (c : w64) (snap snap' : Option SnapshotM) (es : List EntryM) (k : Nat) (T1 V1 : w64) :
    ↑(raftLogN γ) ⊆ E → X0.acks = Y.acks → (∀ k, (Y.acks !! k).isSome → (W.acks !! k).isSome) →
    DurTVLe S0 T1 V1 →
    CutOk S0 snap' es k → (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    VoteHistOkD Y.voted ({ S0 with term := T1, vote := V1 } : RaftState) →
    (∀ T, (Y.camps !! T).isSome → uint.Z T ≤ uint.Z T1) → EvsOk T1 Y →
    ((T1 = S0.term ∧ ((X0.camps !! T1).isSome → (Y.camps !! T1).isSome)) ∨
      (Y.camps !! T1).isSome) →
    ⊢ durPers (GF := GF) γ id S0 X0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      (⌜(T1 = S0.term ∧ ((X0.camps !! T1).isSome ∨ uint.Z T1 = 0 → ∀ F0 k, Y.camps !! T1 = some (F0, k) →
          X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k))) ∨
        (∀ F0 k, Y.camps !! T1 = some (F0, k) → F0 = [])⌝ ∨ noLead γ id T1) -∗
      ([∗map] k ↦ _u ∈ Y.acks, ackInF γ k.1 k.2) -∗ vlogsD γ Y.vlogs Y.acks T1 ={E}=∗
      durPers γ id (S0.cutAtTV T1 V1 snap' es k) Y := by
  intro HlE HXY HYW HTV Hcut Hsn' HvhY HcpY HevY HclY
  -- before any entry or snapshot: `S0`'s log at the batch's term and vote
  have Hraise : snap' = none → k = 0 →
      ⊢ durPers (GF := GF) γ id S0 X0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
        (⌜(T1 = S0.term ∧ ((X0.camps !! T1).isSome ∨ uint.Z T1 = 0 → ∀ F0 k, Y.camps !! T1 = some (F0, k) →
            X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k))) ∨
          (∀ F0 k, Y.camps !! T1 = some (F0, k) → F0 = [])⌝ ∨ noLead γ id T1) -∗
        ([∗map] k ↦ _u ∈ Y.acks, ackInF γ k.1 k.2) -∗ vlogsD γ Y.vlogs Y.acks T1 ={E}=∗
        durPers γ id (S0.cutAtTV T1 V1 snap' es k) Y := by
    intro hs hk
    subst hs hk
    rw [show S0.cutAtTV T1 V1 none es 0 = ({ S0 with term := T1, vote := V1 } : RaftState) by
      simp [RaftState.cutAtTV, RaftState.cutAt]]
    iintro #Hd0 #Hd' #Hlk #HaiY #HvlY
    imodintro
    iapply durPers_raise γ id S0 (S0.next T1 V1 c snap es) X0 Y W T1 V1 HXY HTV rfl rfl HvhY HcpY
      HevY HclY $$ Hd0 Hd' Hlk HaiY HvlY
  rcases Hsn' with Hss | ⟨hs, hk⟩
  rotate_left
  · exact Hraise hs hk
  subst Hss
  obtain ⟨Hk, Hsn⟩ := Hcut
  cases snap' with
  | none =>
    by_cases hk0 : k = 0
    · exact Hraise rfl hk0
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
    have HH : S0.cutAtTV T1 V1 none (e0 :: L) k =
        ({ S0 with
            term := T1, vote := V1,
            base := S0.base,
            ents := S0.ents.take (uint.Z e0.Index' - uint.Z S0.base.index' - 1).toNat ++
              e0 :: L.take (k - 1),
            commit := if uint.Z S0.commit < uint.Z e0.Index' then S0.commit
              else e0.Index' - W64 1 } : RaftState) := by
      simp only [RaftState.cutAtTV, RaftState.cutAt, hk0, ↓reduceIte, Htk,
        appendEnts_cons_above _ _ _ _ Hx0, List.head?_cons]
    have HS' : S0.next T1 V1 c none (e0 :: L) =
        ({ S0 with
            term := T1, vote := V1,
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
    apply durPers_cut_gen E γ id S0 X0 Y W T1 V1 _ _ _ _ _ e0.Index' HlE HXY HYW HTV HvhY HcpY HevY HclY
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
    have HH : S0.cutAtTV T1 V1 (some sn) es k =
        ({ S0 with
            term := T1, vote := V1,
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] (es.take k),
            commit := sn.Metadata'.Index' } : RaftState) := rfl
    have HS' : S0.next T1 V1 c (some sn) es =
        ({ S0 with
            term := T1, vote := V1,
            base := entryID.mk sn.Metadata'.Term' sn.Metadata'.Index',
            ents := appendEnts (entryID.mk sn.Metadata'.Term' sn.Metadata'.Index') [] es,
            commit := c } : RaftState) := rfl
    rw [HH, HS']
    apply durPers_cut_gen E γ id S0 X0 Y W T1 V1 _ _ _ _ _ sn.Metadata'.Index' HlE HXY HYW HTV HvhY
      HcpY HevY HclY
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

/-- (2026-12-01, #66 T3, helper tv) **A step to a cut state at the batch's term and vote over the
maps `Y`** (`durPers_cutY`'s shape, abstracted): from a persistent witness `Pw`, `S0`'s invariants over
`X0` and the batch's over `W`, `Sc`'s over any `Y` with `X0`'s acknowledgements, held by `W`, and
`Y`'s own facts. `durPersR_tailG`/`durPersR_cutG` take it: `CutOk`'s cut (`durPers_cutY_step`), or a
cut through the drop witness raised to the batch's term and vote (`durPers_cutYDrop_step`,
`EnterCutDrop.lean`). -/
abbrev CutYStep (γ : RaftNames) (id : w64) (S0 : RaftState) (X0 W : DurMaps) (c : w64)
    (snap : Option SnapshotM) (es : List EntryM) (T1 V1 : w64) (Sc : RaftState) (Pw : IProp GF) :
    Prop :=
  ∀ (E' : CoPset) (Y : DurMaps), ↑(raftLogN γ) ⊆ E' → X0.acks = Y.acks →
    (∀ k, (Y.acks !! k).isSome → (W.acks !! k).isSome) →
    VoteHistOkD Y.voted ({ S0 with term := T1, vote := V1 } : RaftState) →
    (∀ T, (Y.camps !! T).isSome → uint.Z T ≤ uint.Z T1) → EvsOk T1 Y →
    ((T1 = S0.term ∧ ((X0.camps !! T1).isSome → (Y.camps !! T1).isSome)) ∨
      (Y.camps !! T1).isSome) →
    ⊢ Pw -∗ durPers (GF := GF) γ id S0 X0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      (⌜(T1 = S0.term ∧ ((X0.camps !! T1).isSome ∨ uint.Z T1 = 0 → ∀ F0 k, Y.camps !! T1 = some (F0, k) →
          X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k))) ∨
        (∀ F0 k, Y.camps !! T1 = some (F0, k) → F0 = [])⌝ ∨ noLead γ id T1) -∗
      ([∗map] k ↦ _u ∈ Y.acks, ackInF γ k.1 k.2) -∗ vlogsD γ Y.vlogs Y.acks T1 ={E'}=∗
      durPers γ id Sc Y

/-- `durPers_cutY` as a `CutYStep`: where `CutOk` allows. -/
theorem durPers_cutY_step (γ : RaftNames) (id : w64) (S0 : RaftState) (X0 W : DurMaps) (c : w64)
    (snap snap' : Option SnapshotM) (es : List EntryM) (k : Nat) (T1 V1 : w64) :
    DurTVLe S0 T1 V1 → CutOk S0 snap' es k → (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    CutYStep (GF := GF) γ id S0 X0 W c snap es T1 V1 (S0.cutAtTV T1 V1 snap' es k) iprop(True) := by
  intro HTV Hcut Hsn' E' Y HlE HXY HYW HvhY HcpY HevY HclY
  iintro - Hd0 Hd' Hlk Hai Hvl
  iapply durPers_cutY E' γ id S0 X0 Y W c snap snap' es k T1 V1 HlE HXY HYW HTV Hcut Hsn' HvhY HcpY
    HevY HclY $$ Hd0 Hd' Hlk Hai Hvl

/-- (2026-11-30, #66 tier 2, T1) **The cut at the batch's term and vote, over the pending list `πY`**
(`durPersR_cut`'s last step): the cut state's invariants over `virt E0 πY` (`durPers_cutY`), its campaign
link and closure at `T1` by the entered key (then `T1` is `S0`'s term, the records `S0`'s and the
batch's), or with no key entered: a closed key (`campNone`, a `Prom.close T1` added to the pending
list when nothing pending sets it), or a pending campaign of `T1`, never sent, whose invariants wait
for the node's win mark (`durPersR`'s second disjunct, which the vacancy mints). -/
theorem durPersR_tailG (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (X0 W E0 : DurMaps)
    (πY : List Prom) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (T1 V1 : w64) (Sc : RaftState) (Pw : IProp GF) [Persistent Pw] :
    ↑(raftLogN γ) ⊆ E → X0.acks = (virt E0 πY).acks →
    (∀ k, ((virt E0 πY).acks !! k).isSome → (W.acks !! k).isSome) →
    Sc.term = T1 → CutYStep γ id S0 X0 W c snap es T1 V1 Sc Pw →
    VoteHistOkD (virt E0 πY).voted ({ S0 with term := T1, vote := V1 } : RaftState) →
    (∀ T, ((virt E0 πY).camps !! T).isSome → uint.Z T ≤ uint.Z T1) → EvsOk T1 (virt E0 πY) →
    PromsFresh E0 πY → (∀ p ∈ πY, p.isAck = false) →
    (∀ T d F, Aev.vote T d F ∈ E0.evs → (E0.voted !! T).isSome) →
    (∀ r0, E0.camps !! T1 = some r0 → T1 = S0.term ∧ (X0.camps !! T1).isSome ∧
      ∀ F0 k, (virt E0 πY).camps !! T1 = some (F0, k) →
        X0.camps !! T1 = some (F0, k) ∧ W.camps !! T1 = some (F0, k)) →
    ⊢ Pw -∗ durPers (GF := GF) γ id S0 X0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      promsJust γ id E0 πY -∗ ([∗map] k ↦ _u ∈ (virt E0 πY).acks, ackInF γ k.1 k.2) -∗
      vlogsD γ (virt E0 πY).vlogs (virt E0 πY).acks T1 ={E}=∗
      durPersR γ id Sc E0 := by
  intro HlE HXY HYW Hterm Hcy HvhY HcpY HevY HfrY HnaY HvvE0 Hold
  iintro #Hpw #Hd0 #Hd' #HjY #HaiY #HvlY
  cases HE0 : E0.camps !! T1 with
  | some r0 =>
    -- the key entered: `S0.term`'s, its records `S0`'s and the batch's
    obtain ⟨HTT, HsX, Hrec⟩ := Hold r0 HE0
    have HsY : ((virt E0 πY).camps !! T1).isSome := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp HsX
      cases h : (virt E0 πY).camps !! T1 with
      | some _ => rfl
      | none => exfalso; have := (DurLe_virt E0 πY HfrY).2.2.1 _ _ HE0; rw [h] at this; cases this
    imod Hcy E (virt E0 πY) HlE HXY HYW
      HvhY HcpY HevY (.inr HsY) $$ Hpw Hd0 Hd' [] HaiY HvlY with #Hd
    · ileft; ipureintro; left; exact ⟨HTT, fun _ => Hrec⟩
    imodintro
    unfold durPersR
    iexists πY
    isplitr; · ipureintro; exact ⟨HfrY, HnaY, HvvE0⟩
    iframe HjY
    ileft; iexact Hd
  | none =>
    cases HY : (virt E0 πY).camps !! T1 with
    | some x =>
      by_cases Hxn : x = campNone
      · -- closed by a pending close
        subst Hxn
        imod Hcy E (virt E0 πY) HlE HXY HYW
          HvhY HcpY HevY (.inr (by rw [HY]; rfl)) $$ Hpw Hd0 Hd' [] HaiY HvlY with #Hd
        · ileft; ipureintro; right; intro F0 k' Hk; rw [HY] at Hk; cases Hk; rfl
        imodintro
        unfold durPersR
        iexists πY
        isplitr; · ipureintro; exact ⟨HfrY, HnaY, HvvE0⟩
        iframe HjY
        ileft; iexact Hd
      · -- a pending campaign of `T1`, never sent: given the win mark
        imodintro
        unfold durPersR
        iexists πY
        isplitr; · ipureintro; exact ⟨HfrY, HnaY, HvvE0⟩
        iframe HjY
        iright
        isplitr
        · ipureintro; rw [Hterm]; exact ⟨HE0, ⟨x, HY, Hxn⟩, HevY⟩
        iintro !> #Hm
        rw [Hterm]
        iapply Hcy (↑(raftLogN γ)) (virt E0 πY)
          (fun _ h => h) HXY HYW HvhY HcpY HevY (.inr (by rw [HY]; rfl))
          $$ Hpw Hd0 Hd' [] HaiY HvlY
        iright; unfold noLead; iright; iright; iexact Hm
    | none =>
      -- nothing sets the key: close it, at the end of the pending list
      have HYc : virt E0 (πY ++ [.close T1]) = (virt E0 πY).add (.close T1) := virt_snoc _ _ _
      have HfrC : PromsFresh E0 (πY ++ [.close T1]) := PromsFresh_snoc _ _ _ HfrY HY
      have HnaC : ∀ p ∈ πY ++ [.close T1], p.isAck = false := by
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact HnaY p h
        · simp only [List.mem_singleton] at h; subst h; rfl
      ihave #HjC : promsJust γ id E0 (πY ++ [.close T1]) $$ []
      · iapply promsJust_snoc $$ HjY
        unfold promJust promNeed
        iintro !> -; itrivial
      have HcN : (virt E0 (πY ++ [.close T1])).camps !! T1 = some campNone := by
        rw [HYc]; exact GMap.lookup_insert_eq _ _ _
      imod Hcy E (virt E0 (πY ++ [.close T1])) HlE
        (by rw [HYc]; exact HXY) (by rw [HYc]; exact HYW) (by rw [HYc]; exact HvhY)
        (fun T hT => by
          rw [HYc] at hT
          show uint.Z T ≤ uint.Z T1
          by_cases e : T1 = T
          · rw [e]; exact Int.le_refl _
          · have hT' : ((<[T1 := campNone]> (virt E0 πY).camps) !! T).isSome := hT
            rw [GMap.lookup_insert_ne _ _ e] at hT'; exact HcpY T hT')
        (by rw [HYc]; exact HevY) (.inr (by rw [HcN]; rfl)) $$ Hpw Hd0 Hd' [] [] [] with #Hd
      · ileft; ipureintro; right; intro F0 k' Hk; rw [HcN] at Hk; cases Hk; rfl
      · have Ha : ((virt E0 πY).add (.close T1)).acks = (virt E0 πY).acks := rfl
        rw [HYc, Ha]; iexact HaiY
      · have Ha : ((virt E0 πY).add (.close T1)).acks = (virt E0 πY).acks := rfl
        have Hl : ((virt E0 πY).add (.close T1)).vlogs = (virt E0 πY).vlogs := rfl
        rw [HYc, Ha, Hl]; iexact HvlY
      imodintro
      unfold durPersR
      iexists πY ++ [.close T1]
      isplitr; · ipureintro; exact ⟨HfrC, HnaC, HvvE0⟩
      iframe HjC
      ileft; iexact Hd

/-- (2026-11-30, S0) **The durable invariants of a batch cut part way, its term and vote written or
not** (`RaftState.cutAtTV` at the batch's term `T1` and vote `V1`; at A's points `S0`'s): from those
of the state before the batch (`S0`, over the entered maps `E0`, some promises possibly pending) and
of the batch (`S0.next T1 V1 c snap es`, over its maps `W = virt E0 π`), for a term and vote past
`S0`'s (`DurTVLe`), cut where `CutOk` allows (the batch's snapshot `snap`, or before it: `snap'`
none at `k = 0`). Nothing of the batch is entered: the cut is over `E0`, with the batch's vote
pending if `E0` has no vote at `T1` and `V1` is one (the campaign records before it in the batch,
then the vote, `durPersR`); a vote `S0` had pending is dropped (the batch's term and vote are past
it, and its batch was never sent). -/
theorem durPersR_cutG (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (π : List Prom) (c : w64) (snap : Option SnapshotM) (es : List EntryM)
    (T1 V1 : w64) (Sc : RaftState) (Pw : IProp GF) [Persistent Pw] :
    ↑(raftLogN γ) ⊆ E → W = virt E0 π → PromsFresh E0 π → DurTVLe S0 T1 V1 →
    Sc.term = T1 → CutYStep γ id S0 (virt E0 []) W c snap es T1 V1 Sc Pw →
    ⊢ Pw -∗ durPers (GF := GF) γ id S0 E0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      promsJust γ id E0 π -∗ ([∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2) ={E}=∗
      durPersR γ id Sc E0 := by
  intro HlE HW Hfr HTV Hterm Hcy
  iintro #Hpw #Hd00 #Hd' #Hj #Hai
  -- `S0`'s maps: the entered ones (`πp0 = []`)
  obtain ⟨πp0, Hπp0⟩ : ∃ πp0 : List Prom, πp0 = [] := ⟨[], rfl⟩
  have Hfr0 : PromsFresh E0 πp0 := by rw [Hπp0]; exact PromsFresh_nil E0
  have Hna0 : ∀ p ∈ πp0, p.isAck = false := by rw [Hπp0]; intro p h; cases h
  ihave #Hd0 : durPers γ id S0 (virt E0 πp0) $$ []
  · rw [Hπp0, virt_nil]; iexact Hd00
  -- `S0`'s maps `X0`: the entered ones with its pending campaign records and votes
  have HX0a : (virt E0 πp0).acks = E0.acks := virt_noAck_acks E0 πp0 Hna0
  have HleX : DurLe E0 (virt E0 πp0) := DurLe_virt E0 πp0 Hfr0
  have HleW : DurLe E0 W := by rw [HW]; exact DurLe_virt E0 π Hfr
  ihave %Hp0 : ⌜EvsOk S0.term (virt E0 πp0) ∧ (∀ k, ((virt E0 πp0).acks !! k).isSome →
      uint.Z k.1 ≤ uint.Z S0.term)⌝ $$ []
  · iunfold durPers at Hd0
    icases Hd0 with ⟨%kd, %fp, %Hp, -⟩
    ipureintro; exact ⟨Hp.2.2.2.1, Hp.2.1⟩
  ihave %HcpE0 : ⌜∀ T, (E0.camps !! T).isSome → uint.Z T ≤ uint.Z S0.term⌝ $$ []
  · iunfold durPers at Hd00
    icases Hd00 with ⟨%kd, %fp, %Hp, -⟩
    ipureintro; exact Hp.2.2.1
  -- an entered key at `T1` is `S0.term`'s
  have HTTk : ∀ r0, E0.camps !! T1 = some r0 → T1 = S0.term := by
    intro r0 hr
    have h1 := HcpE0 T1 (by rw [hr]; rfl)
    exact uint_Z_inj.mp (by have := HTV.1; omega)
  ihave %HpW : ⌜VoteHistOkD W.voted (S0.next T1 V1 c snap es) ∧
      (∀ k, (W.acks !! k).isSome → uint.Z k.1 ≤ uint.Z T1) ∧
      (∀ T, (W.camps !! T).isSome → uint.Z T ≤ uint.Z T1) ∧ EvsOk T1 W⌝ $$ []
  · iunfold durPers at Hd'
    icases Hd' with ⟨%kd, %fp, %Hp, -⟩
    ipureintro; exact ⟨Hp.1, Hp.2.1, Hp.2.2.1, Hp.2.2.2.1⟩
  ihave #HvlW : vlogsD γ W.vlogs W.acks (S0.next T1 V1 c snap es).term $$ []
  · iunfold durPers at Hd'
    icases Hd' with ⟨%kd, %fp, -, -, -, -, #Hv, -⟩
    unfold vlogsD; iexact Hv
  ihave #HvlX : vlogsD γ (virt E0 πp0).vlogs (virt E0 πp0).acks S0.term $$ []
  · iunfold durPers at Hd0
    icases Hd0 with ⟨%kd, %fp, -, -, -, -, #Hv, -⟩
    unfold vlogsD; iexact Hv
  obtain ⟨HvhW, -, HcpW, HevW⟩ := HpW
  obtain ⟨HevX, -⟩ := Hp0
  have HT01 : uint.Z S0.term ≤ uint.Z T1 := HTV.1
  have HaW : ∀ k, (E0.acks !! k).isSome → (W.acks !! k).isSome := HleW.2.1
  -- the entered maps' events, in term order, at most `T1`, their acknowledgements entered
  have HvvE0 : ∀ T d F, Aev.vote T d F ∈ E0.evs → (E0.voted !! T).isSome := by
    have h := HevX.2.2.2; rw [Hπp0, virt_nil] at h; exact h
  have HevE0 : EvsOk T1 E0 := by
    refine ⟨EvSorted_prefix _ _ HleW.2.2.2.2 HevW.1,
      fun e he => HevW.2.1 e (HleW.2.2.2.2.subset he), fun t i hi => ?_, HvvE0⟩
    rw [← HX0a]; exact HevX.2.2.1 t i (HleX.2.2.2.2.subset hi)
  have HvdE0 : ∀ t, (E0.voted !! t).isSome → uint.Z t ≤ uint.Z T1 := by
    intro t ht
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
    exact HvhW.1 t (by rw [HleW.1 t v hv]; rfl)
  by_cases Hstd : E0.voted !! T1 = (if V1 = W64 0 then none else some V1)
  · -- the vote entered (or none): no promise pending
    iapply durPersR_tailG E γ id S0 (virt E0 πp0) W E0 [] c snap es T1 V1 Sc Pw HlE HX0a HaW Hterm
      (by rw [Hπp0]; exact Hcy) ⟨HvdE0, Hstd⟩ (fun T hT => HcpW T (by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
        rw [HleW.2.2.1 T x hx]; rfl)) HevE0 (PromsFresh_nil E0) (fun p h => by cases h) HvvE0
      (fun r0 hr => ⟨HTTk r0 hr, by rw [HleX.2.2.1 _ _ hr]; rfl,
        fun F0 k Hk => ⟨HleX.2.2.1 _ _ Hk, HleW.2.2.1 _ _ Hk⟩⟩) $$ Hpw Hd0 Hd' [] [] []
    · unfold promsJust; iapply (BigSepL.bigSepL_nil).2; iempintro
    · rw [virt_nil]; iexact Hai
    · rw [virt_nil]
      iapply vlogsD_sub γ (virt E0 πp0).vlogs E0.vlogs (virt E0 πp0).acks E0.acks S0.term T1
        (fun n x hx => ⟨n, HleX.2.2.2.1 n x hx⟩) (fun k hk => by rw [HX0a]; exact hk) HT01
        $$ [HvlX]
      unfold vlogsD; iexact HvlX
  -- the vote pending: the batch's, with the campaign records before it
  have Hnone : E0.voted !! T1 = none ∧ V1 ≠ W64 0 := by
    have hW : W.voted !! T1 = (if V1 = W64 0 then none else some V1) := HvhW.2
    cases h0 : E0.voted !! T1 with
    | none =>
      refine ⟨rfl, fun hv => Hstd (by rw [h0, hv]; rfl)⟩
    | some x =>
      exfalso
      have h1 := HleW.1 T1 x h0
      rw [hW] at h1
      by_cases hv : V1 = W64 0
      · rw [if_pos hv] at h1; cases h1
      · rw [if_neg hv] at h1; cases h1
        exact Hstd (by rw [h0, if_neg hv])
  have hWv : (virt E0 π).voted !! T1 = some V1 := by
    have hW : W.voted !! T1 = (if V1 = W64 0 then none else some V1) := HvhW.2
    rw [← HW, hW, if_neg Hnone.2]
  obtain ⟨kv, d, Fv, Hkv⟩ := virt_vote_found π E0 T1 V1 Hfr Hnone.1 hWv
  have Hkvlt : kv < π.length := (List.getElem?_eq_some_iff.mp Hkv).1
  have Htk1 : π.take (kv + 1) = π.take kv ++ [.vote T1 V1 d Fv] := by
    rw [List.take_succ, Hkv]; rfl
  obtain ⟨HfrA, HfrB⟩ := PromsFresh_append (π.take (kv + 1)) (π.drop (kv + 1)) E0
    (by rw [List.take_append_drop]; exact Hfr)
  rw [Htk1] at HfrA HfrB
  obtain ⟨HfrA1, HfrA2⟩ := PromsFresh_append (π.take kv) [.vote T1 V1 d Fv] E0 HfrA
  have HvoteFresh : (virt E0 (π.take kv)).voted !! T1 = none := by
    have := HfrA2 0 _ rfl
    simpa [PromFresh, virt_nil] using this
  -- the vote's vote-time log, in `W`
  have HvlKey : W.vlogs !! vlogKey (virt E0 (π.take kv)).vlogs = some ((T1, d), Fv) := by
    have Hle2 := DurLe_virt (virt E0 (π.take kv ++ [.vote T1 V1 d Fv])) (π.drop (kv + 1)) HfrB
    rw [← virt_append, ← Htk1, List.take_append_drop, ← HW] at Hle2
    apply Hle2.2.2.2.1
    rw [Htk1, virt_snoc]
    show (<[vlogKey (virt E0 (π.take kv)).vlogs := ((T1, d), Fv)]> (virt E0 (π.take kv)).vlogs) !!
      vlogKey (virt E0 (π.take kv)).vlogs = some ((T1, d), Fv)
    exact GMap.lookup_insert_eq _ _ _
  -- the pending list and its maps `Y`
  obtain ⟨HCv, HCa, HCl, HCe, HCc⟩ := virt_campsOf (π.take kv) E0 E0 rfl
  have HleC : DurLe (virt E0 (π.take kv)) W := by
    have := DurLe_virt (virt E0 (π.take kv)) (π.drop kv) (PromsFresh_append (π.take kv) (π.drop kv) E0
      (by rw [List.take_append_drop]; exact Hfr)).2
    rwa [← virt_append, List.take_append_drop, ← HW] at this
  have HYeq : virt E0 (campsOf (π.take kv) ++ [.vote T1 V1 d Fv]) =
      DurMaps.mk (<[T1 := V1]> E0.voted) E0.acks (virt E0 (π.take kv)).camps
        (<[vlogKey E0.vlogs := ((T1, d), Fv)]> E0.vlogs) (E0.evs ++ [Aev.vote T1 d Fv]) := by
    rw [virt_snoc]
    show DurMaps.mk _ _ _ _ _ = _
    rw [HCv, HCa, HCc, HCl, HCe]
  have HfrP : PromsFresh E0 (campsOf (π.take kv) ++ [.vote T1 V1 d Fv]) := by
    apply PromsFresh_snoc
    · exact PromsFresh_campsOf (π.take kv) E0 E0 rfl HfrA1
    · show (virt E0 (campsOf (π.take kv))).voted !! T1 = none
      rw [HCv]; exact Hnone.1
  have HnaP : ∀ p ∈ campsOf (π.take kv) ++ [.vote T1 V1 d Fv], p.isAck = false := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact campsOf_noAck _ p h
    · simp only [List.mem_singleton] at h; subst h; rfl
  -- the pending list's justifications: the batch's, at the maps before each
  ihave #HjP : promsJust γ id E0 (campsOf (π.take kv) ++ [.vote T1 V1 d Fv]) $$ []
  · have Hπ : π = π.take kv ++ (.vote T1 V1 d Fv :: π.drop (kv + 1)) := by
      rw [← List.singleton_append, ← List.append_assoc, ← Htk1, List.take_append_drop]
    ihave #Hj' : promsJust γ id E0 (π.take kv ++ (.vote T1 V1 d Fv :: π.drop (kv + 1))) $$ []
    · rw [← Hπ]; iexact Hj
    icases (promsJust_append γ id (π.take kv) _ E0).1 $$ Hj' with ⟨#Hj1, #Hj2⟩
    icases (promsJust_cons γ id _ _ _).1 $$ Hj2 with ⟨#Hjv, -⟩
    iapply promsJust_snoc
    · iapply promsJust_campsOf γ id (π.take kv) E0 E0 rfl (fun k hk => hk) $$ Hj1
    · iapply promJust_sub γ id (virt E0 (π.take kv)) (virt E0 (campsOf (π.take kv))) _ HCc.symm
        (fun k hk => by
          rw [HCa] at hk
          exact (DurLe_virt E0 (π.take kv) HfrA1).2.1 k hk) $$ Hjv
  -- the cut over `Y`
  have HvhY : VoteHistOkD (<[T1 := V1]> E0.voted) ({ S0 with term := T1, vote := V1 } : RaftState) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · by_cases e : t = T1
      · rw [e]; exact Int.le_refl _
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at ht; exact HvdE0 t ht
    · show (<[T1 := V1]> E0.voted) !! T1 = (if V1 = W64 0 then none else some V1)
      rw [GMap.lookup_insert_eq, if_neg Hnone.2]
  have HcpY : ∀ T, ((virt E0 (π.take kv)).camps !! T).isSome → uint.Z T ≤ uint.Z T1 := by
    intro T hT
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hT
    exact HcpW T (by rw [HleC.2.2.1 T x hx]; rfl)
  have HevY : EvsOk T1 (DurMaps.mk (<[T1 := V1]> E0.voted) E0.acks (virt E0 (π.take kv)).camps
      (<[vlogKey E0.vlogs := ((T1, d), Fv)]> E0.vlogs) (E0.evs ++ [Aev.vote T1 d Fv])) := by
    refine ⟨EvSorted_snoc _ _ HevE0.1 (fun e he => by simpa [aevTerm] using HevE0.2.1 e he),
      fun e he => ?_, fun t i hi => ?_, fun T' d' F' hv => ?_⟩
    · rcases List.mem_append.mp he with h | h
      · exact HevE0.2.1 e h
      · simp only [List.mem_singleton] at h; subst h; simp [aevTerm]
    · rcases List.mem_append.mp hi with h | h
      · exact HevE0.2.2.1 t i h
      · simp at h
    · show ((<[T1 := V1]> E0.voted) !! T').isSome
      by_cases e : T1 = T'
      · rw [e, GMap.lookup_insert_eq]; rfl
      · rw [GMap.lookup_insert_ne _ _ e]
        rcases List.mem_append.mp hv with h | h
        · exact HvvE0 T' d' F' h
        · simp only [List.mem_singleton, Aev.vote.injEq] at h; exact absurd h.1.symm e
  ihave #HvlY : vlogsD γ (<[vlogKey E0.vlogs := ((T1, d), Fv)]> E0.vlogs) E0.acks T1 $$ []
  · unfold vlogsD
    iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (x : (w64 × Bool) × List EntryM) =>
      iprop(⌜uint.Z x.1.1 ≤ uint.Z T1⌝ ∗ [∗map] k ↦ _u ∈ E0.acks, ∀ (_ : uint.Z k.1 < uint.Z x.1.1),
        hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2))) (vlogKey_fresh E0.vlogs)).2
    isplitr
    · ihave #Hv := vlogsD_sub γ W.vlogs {[vlogKey E0.vlogs := ((T1, d), Fv)]} W.acks E0.acks
        (S0.next T1 V1 c snap es).term T1
        (fun n x hx => by
          by_cases e : vlogKey E0.vlogs = n
          · subst e; rw [GMap.lookup_singleton] at hx; cases hx
            exact ⟨_, HvlKey⟩
          · rw [GMap.lookup_singleton_ne _ e] at hx; cases hx) HaW (Int.le_refl _) $$ [HvlW]
      · unfold vlogsD; iexact HvlW
      iunfold vlogsD at Hv
      iapply (BigSepM.bigSepM_lookup (Φ := fun (_ : Nat) (x : (w64 × Bool) × List EntryM) =>
        iprop(⌜uint.Z x.1.1 ≤ uint.Z T1⌝ ∗ [∗map] k ↦ _u ∈ E0.acks,
          ∀ (_ : uint.Z k.1 < uint.Z x.1.1), hist (GF := GF) γ x.2 k.1 k.2 (vbnd x.1.1 x.1.2)))
        (GMap.lookup_singleton _ _)) $$ Hv
    · ihave #Hv := vlogsD_sub γ (virt E0 πp0).vlogs E0.vlogs (virt E0 πp0).acks E0.acks S0.term T1
        (fun n x hx => ⟨n, HleX.2.2.2.1 n x hx⟩) (fun k hk => by rw [HX0a]; exact hk) HT01 $$ [HvlX]
      · unfold vlogsD; iexact HvlX
      iunfold vlogsD at Hv; iexact Hv
  iapply durPersR_tailG E γ id S0 (virt E0 πp0) W E0 (campsOf (π.take kv) ++ [.vote T1 V1 d Fv]) c snap
      es T1 V1 Sc Pw HlE (by rw [HYeq]; exact HX0a) (by rw [HYeq]; exact HaW) Hterm
      (by rw [Hπp0]; exact Hcy)
      (by rw [HYeq]; exact HvhY) (by rw [HYeq]; exact HcpY) (by rw [HYeq]; exact HevY) HfrP HnaP HvvE0
      (fun r0 Hr0 => by
        have HTT := HTTk r0 Hr0
        refine ⟨HTT, by rw [HleX.2.2.1 _ _ Hr0]; rfl, fun F0 k Hk => ?_⟩
        rw [HYeq] at Hk
        have Hk' : (virt E0 (π.take kv)).camps !! T1 = some (F0, k) := Hk
        rw [(DurLe_virt E0 (π.take kv) HfrA1).2.2.1 _ _ Hr0] at Hk'
        cases Hk'
        exact ⟨HleX.2.2.1 _ _ Hr0, HleW.2.2.1 _ _ Hr0⟩) $$ Hpw Hd0 Hd' HjP [] []
  · rw [HYeq]; iexact Hai
  · rw [HYeq]; iexact HvlY

/-- (2026-11-30, S0) **`durPersR_cutG` where `CutOk` allows** (the batch's snapshot `snap`, or
before it: `snap'` none at `k = 0`): the cut at the batch's term and vote (`durPers_cutY`). -/
theorem durPersR_cut (E : CoPset) (γ : RaftNames) (id : w64) (S0 : RaftState) (E0 W : DurMaps)
    (π : List Prom) (c : w64) (snap snap' : Option SnapshotM) (es : List EntryM) (k : Nat)
    (T1 V1 : w64) :
    ↑(raftLogN γ) ⊆ E → W = virt E0 π → PromsFresh E0 π → DurTVLe S0 T1 V1 →
    CutOk S0 snap' es k → (snap' = snap ∨ (snap' = none ∧ k = 0)) →
    ⊢ durPers (GF := GF) γ id S0 E0 -∗ durPers γ id (S0.next T1 V1 c snap es) W -∗
      promsJust γ id E0 π -∗ ([∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2) ={E}=∗
      durPersR γ id (S0.cutAtTV T1 V1 snap' es k) E0 := by
  intro HlE HW Hfr HTV Hcut Hsn'
  iintro #Hd0 #Hd' #Hj #Hai
  iapply durPersR_cutG E γ id S0 E0 W π c snap es T1 V1 (S0.cutAtTV T1 V1 snap' es k) iprop(True)
    HlE HW Hfr HTV rfl (durPers_cutY_step γ id S0 (virt E0 []) W c snap snap' es k T1 V1 HTV Hcut Hsn')
    $$ [] Hd0 Hd' Hj Hai
  itrivial

/-- (#66 landing point A) **The durable invariants of a batch cut part way** (`RaftState.cutAt`), for a
batch that keeps the term and the vote: `durPers_cutY` at `S0`'s term and vote, over the entered
maps `E0` (nothing of the batch entered). -/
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
  iintro #Hd0 #Hd' #Hfr
  ihave %Hp0 : ⌜VoteHistOkD E0.voted S0 ∧ (∀ T, (E0.camps !! T).isSome → uint.Z T ≤ uint.Z S0.term) ∧
      EvsOk S0.term E0⌝ $$ []
  · iunfold durPers at Hd0
    icases Hd0 with ⟨%kd, %fp, %Hp, -⟩
    ipureintro; exact ⟨Hp.1, Hp.2.2.1, Hp.2.2.2.1⟩
  ihave #Hai : [∗map] k ↦ _u ∈ E0.acks, ackInF γ k.1 k.2 $$ []
  · iunfold durPers at Hd0
    icases Hd0 with ⟨%kd, %fp, -, -, -, -, -, -, -, -, -, -, -, #Hw, -⟩
    iapply Hw $$ Hfr
  ihave #Hvl : vlogsD γ E0.vlogs E0.acks S0.term $$ []
  · iunfold durPers at Hd0
    icases Hd0 with ⟨%kd, %fp, -, -, -, -, #Hv, -⟩
    unfold vlogsD; iexact Hv
  rw [← RaftState.cutAtTV_self]
  iapply durPers_cutY E γ id S0 E0 E0 W c snap snap es k S0.term S0.vote HlE rfl HDle.2.1
    ⟨Int.le_refl _, fun _ => .inr rfl⟩ Hcut (.inl rfl) ⟨Hp0.1.1, Hp0.1.2⟩ Hp0.2.1 Hp0.2.2
    (.inl ⟨rfl, fun h => h⟩)
    $$ Hd0 Hd' [] Hai Hvl
  ileft; ipureintro; left
  exact ⟨rfl, fun _ F0 k Hk => ⟨Hk, HDle.2.2.1 _ _ Hk⟩⟩

end cut

end EtcdGrove
end Perennial
