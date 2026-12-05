/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_ClientBatch__PbModelSize.lean` (`LeaseLeasesResponse`'s without its
`Header`): a range loop over `Messages` (`PbEncLoop.lean`'s `sizeStep`): each element's size by
`ProposerMessage_ClientBatch_SingleMessage`'s `PbModelSize(cached)` (under its witness when cached), the running sum
`qpPmSingleRepSize` of the elements so far, and, uncached, their witnesses collected; the cache stored into the
level's invariant (frozen) or struct (owned).
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch_SingleMessage__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance qpPmBatch_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPmBatch_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem qpPmBatch_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its elements' witnesses. -/
theorem qpPmBatchFresh_split (l : Loc) (c : QpPmBatchC) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Messages"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpPmBatchFresh l c else True) -∗
      (if fr then pbFresh raxos.replica.src.ProposerMessage_ClientBatch l c.uf (qpPmBatchSize c) else True) ∗
      (if fr then qpPmBatchSubFresh ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold qpPmBatchFresh
    iintro #HP #HS ⟨#Hpf, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem qpPmBatchSubFresh_kv (ps : List Loc) (c : QpPmBatchC) (j : Nat) (p : Loc) (k : QpPmSingleC)
    (hp : ps[j]? = some p) (hk : c.msgs[j]? = some k) (fr : Bool) :
    (if fr then qpPmBatchSubFresh (GF := GF) ps c else True) ⊢ (if fr then qpPmSingleFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmBatchSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem qpPmSingleFresh_acc_step (ps : List Loc) (ks : List QpPmSingleC) (j : Nat) (p : Loc) (k : QpPmSingleC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → qpPmSingleSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, qpPmSingleFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ qpPmSingleFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), qpPmSingleFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem qpPmSingleRecSize_of_mem_le (ks : List QpPmSingleC) (j : Nat) (k : QpPmSingleC) (hk : ks[j]? = some k) :
    qpPmSingleRecSize k ≤ qpPmSingleRepSize ks :=
  qpPmSingleRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem qpPmSingleRepSize_take_le (ks : List QpPmSingleC) (j : Nat) : qpPmSingleRepSize (ks.take j) ≤ qpPmSingleRepSize ks := by
  unfold qpPmSingleRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: `Sender`'s part. -/
abbrev qpPmBatchPre (c : QpPmBatchC) : Nat := varSize c.sender

theorem qpPmBatchSize_eq (c : QpPmBatchC) :
    qpPmBatchSize c = qpPmBatchPre c + qpPmSingleRepSize c.msgs + EtcdPb.lenSize c.id + c.uf.length := by
  unfold qpPmBatchSize qpPmBatchPre; omega

/-- One element's size added to the running sum. -/
theorem qpPmBatch_loopStep (c : QpPmBatchC) (j : Nat) (k : QpPmSingleC) (hk : c.msgs[j]? = some k)
    (nv kw : w64) (hn : qpPmBatchSize c < 2 ^ 63 → sint.Z nv = (qpPmBatchPre c + qpPmSingleRepSize (c.msgs.take j) : Nat))
    (hkw : qpPmSingleSize k < 2 ^ 63 → sint.Z kw = qpPmSingleSize k) :
    qpPmBatchSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (qpPmBatchPre c + qpPmSingleRepSize (c.msgs.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpPmSingleRepSize_take_le c.msgs (j + 1)
  rw [qpPmSingleRepSize_take_succ c.msgs j k hk] at hle ⊢
  have hs := qpPmBatchSize_eq c
  have hkr : qpPmSingleRecSize k = 1 + varintSize (qpPmSingleSize k) + qpPmSingleSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((qpPmBatchPre c + qpPmSingleRepSize (c.msgs.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- A set `int64`'s part (its tag and varint). -/
theorem qpPmBatch_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem qpPmBatch_sndX (c : QpPmBatchC) (nv x : w64) (hxc : c.sender = x) (hx : ¬ x = 0)
    (hn : qpPmBatchSize c < 2 ^ 63 → sint.Z nv = 0) :
    qpPmBatchSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (varSize c.sender : Nat) := by
  intro hb; subst hxc; have hs := qpPmBatchSize_eq c
  have := qpPmBatch_varStep nv c.sender 0 hx (by rw [hn hb]; rfl) (by simp only [qpPmBatchPre] at hs; omega)
  simpa using this

theorem qpPmBatch_snd0 (c : QpPmBatchC) (nv x : w64) (hxc : c.sender = x) (hx : x = 0)
    (hn : qpPmBatchSize c < 2 ^ 63 → sint.Z nv = 0) :
    qpPmBatchSize c < 2 ^ 63 → sint.Z nv = (varSize c.sender : Nat) := by
  intro hb; subst hxc; rw [hn hb]; simp [varSize, hx]

theorem qpPmBatch_idX (c : QpPmBatchC) (nv : w64) (e : List w8) (hec : c.id = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63)
    (hn : qpPmBatchSize c < 2 ^ 63 → sint.Z nv = (qpPmBatchPre c + qpPmSingleRepSize c.msgs : Nat)) :
    qpPmBatchSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (qpPmBatchPre c + qpPmSingleRepSize c.msgs + EtcdPb.lenSize c.id : Nat) := by
  intro hb; subst hec; have hs := qpPmBatchSize_eq c
  have hls : EtcdPb.lenSize c.id = 1 + varintSize c.id.length + c.id.length := by
    unfold EtcdPb.lenSize; rw [if_neg he]
  have hk : sint.Z (W64 c.id.length) = c.id.length := by word
  rw [hls] at hs ⊢
  rw [sizeStep nv (W64 c.id.length) _ c.id.length (hn hb) hk (by omega)]
  push_cast; omega

theorem qpPmBatch_id0 (c : QpPmBatchC) (nv : w64) (e : List w8) (hec : c.id = e) (he : e = [])
    (hn : qpPmBatchSize c < 2 ^ 63 → sint.Z nv = (qpPmBatchPre c + qpPmSingleRepSize c.msgs : Nat)) :
    qpPmBatchSize c < 2 ^ 63 →
      sint.Z nv = (qpPmBatchPre c + qpPmSingleRepSize c.msgs + EtcdPb.lenSize c.id : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- The size after the loop, `Id` and the unknown fields. -/
theorem qpPmBatch_loopEnd (c : QpPmBatchC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : qpPmBatchSize c < 2 ^ 63 →
      sint.Z nv = (qpPmBatchPre c + qpPmSingleRepSize c.msgs + EtcdPb.lenSize c.id : Nat)) :
    qpPmBatchSize c < 2 ^ 63 → sint.Z (nv + L) = qpPmBatchSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [qpPmBatchSize_eq] at hb; omega)]
  rw [qpPmBatchSize_eq]
  push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_ClientBatch.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpPmBatchRoC_cells l c $$ Hro
  iunfold qpPmBatchRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold qpPmBatchSubs at Hsubs
  icases Hsubs with ⟨%ss, %ps, #HSe, #HId, #HP, #HS, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := qpPmBatchFresh_split l c ss ps fr $$ HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.ProposerMessage_ClientBatch l c.uf (qpPmBatchSize c) fr $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.ProposerMessage_ClientBatch l c.uf γ sc o (qpPmBatchSize c) fr $$ Ho Hset
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists sc
  iframe Hsc
  iintro Hsc
  imod Hclose2 with -
  imod Hclose $$ [Hst Hsc Ho] with -
  · inext; iexists st, sc, o; iframe
  imodintro
  wp_auto
  wp_if_destruct
  · iapply HΦ
    isplitr
    · ipureintro
      intro hsz
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h.1
  -- the size: each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, ks, e, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Sender`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
            "%Hnv1" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.sender : Nat)⌝)
      with [n m] as ⟨%nv1, n, m, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.msgs = ks ∧ qpPmBatchSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, qpPmSingleFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmBatchPre rc + qpPmSingleRepSize (rc.msgs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      rw [Hnv1 hb]
      simp [qpPmBatchPre, qpPmSingleRepSize]
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := qpPmBatchSubFresh_kv ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.msgs[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmBatchSize rc < 2 ^ 63 → qpPmSingleSize en < 2 ^ 63 := by
        intro hb
        have := qpPmSingleRecSize_of_mem_le rc.msgs j en hen'
        rw [qpPmBatchSize_eq] at hb
        unfold qpPmSingleRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmSingleFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPmBatch_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (hcf rfl)) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.msgs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmBatchSize rc < 2 ^ 63 → sint.Z nv = (qpPmBatchPre rc + qpPmSingleRepSize rc.msgs : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
              "%Hnv5" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv5 = (qpPmBatchPre rc + qpPmSingleRepSize rc.msgs + EtcdPb.lenSize rc.id : Nat)⌝)
        with [n m] as ⟨%nv5, n, m, %Hnv5⟩
      · first
          | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
      · first
          | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
      have key := qpPmBatch_loopEnd rc nv5 us.len hul' Hnv5
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        rw [← hM] at key
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iinv Hinv with >Hi Hclose
        all_goals (try (show (_ : CoPset) ⊆ _; first | solve_ndisj | simp | trace_state))
        icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
        iintro Hclose2
        inext
        iexists sc'
        iframe Hsc
        iintro Hsc
        imod Hclose2 with -
        imod pbCacheSt_store_set raxos.replica.src.ProposerMessage_ClientBatch l _ γ sc' o' _ _
            (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
              (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        isplitr
        · ipureintro; exact key
        · iintro %Hc
          first
            | (exfalso; revert Hc; simp; done)
            | (unfold qpPmBatchFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _
               iframe HP HS
               unfold qpPmBatchSubFresh
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem qpPmBatchOwnPre_split (sc : w32) (ps : List Loc) (c : QpPmBatchC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (qpPmBatchSize c)⌝ ∗ qpPmBatchSubFresh (GF := GF) ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (qpPmBatchSize c)⌝ ∗
        (if cached then qpPmBatchSubFresh ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_ClientBatch.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_ClientBatch.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := qpPmBatchOwnPre_split sc ps c cached $$ Hpre
  iunfold qpPmBatchOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hX1, hX3, hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, S, us, X1, SS, X3⟩
  simp only at hX1 hX3 hss hsc Hul ⊢
  subst X1 X3 SS S
  iStructNamed Hl
  irename : ("_" ∷ True : IProp GF) => Htriv
  iclear Htriv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl0]; wp_auto)
  rotate_left
  -- cached: the size cache (the size: the caller's premise)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
  iintro Hclose
  inext
  iexists sc
  iframe sizeCache
  iintro sizeCache
  imod Hclose with -
  imodintro
  wp_auto
  wp_if_destruct
  · have hsc := Hsc0 rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold qpPmBatchOwnP
      iexists (raxos.replica.src.ProposerMessage_ClientBatch.mk st _ us _ ss _)
      isplitl [state Sender Messages Id unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      refine ⟨?_, hsc⟩
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %_; iexact Hsf
  -- the size: each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, ks, e, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Sender`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
            "Sender" ∷ l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Sender"] ↦ x ∗
            "%Hnv1" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.sender : Nat)⌝)
      with [n m Sender] as ⟨%nv1, n, m, Sender, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmBatch_sndX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpPmBatch_snd0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.msgs = ks ∧ qpPmBatchSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, qpPmSingleFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmBatchPre rc + qpPmSingleRepSize (rc.msgs.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      rw [Hnv1 hb]
      simp [qpPmBatchPre, qpPmSingleRepSize]
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := qpPmBatchSubFresh_kv ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold qpPmBatchSubFresh at Hsf'
           icases Hsf' with #H
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSingleFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := qpPmBatch_iteT _ $$ H')
        | ihave #Hxf := qpPmBatch_iteF (qpPmSingleFresh (GF := GF) p en)
      wp_apply (wp_SlotSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.msgs[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmBatchSize rc < 2 ^ 63 → qpPmSingleSize en < 2 ^ 63 := by
        intro hb
        have := qpPmSingleRecSize_of_mem_le rc.msgs j en hen'
        rw [qpPmBatchSize_eq] at hb
        unfold qpPmSingleRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmSingleFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPmBatch_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr rfl) hb | exact Hkw trivial hb | exact Hkw hb)
    · have hc := rangeIdx_end j ss.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = ks.length := by omega
      subst hjl
      have hpl : ps.length = ks.length := Hll
      have e1 : ps.take ks.length = ps := by rw [← hpl, List.take_length]
      have e2 : ks.take ks.length = ks := List.take_length
      simp only [e1, e2]
      have hrk : rc.msgs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmBatchSize rc < 2 ^ 63 → sint.Z nv = (qpPmBatchPre rc + qpPmSingleRepSize rc.msgs : Nat) := by
        rw [hrk]; exact Hn
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
              "Id" ∷ l.[raxos.replica.src.ProposerMessage_ClientBatch, go!"Id"] ↦ e ∗
              "%Hnv5" ∷ ⌜qpPmBatchSize rc < 2 ^ 63 → sint.Z nv5 = (qpPmBatchPre rc + qpPmSingleRepSize rc.msgs + EtcdPb.lenSize rc.id : Nat)⌝)
        with [n m Id] as ⟨%nv5, n, m, Id, %Hnv5⟩
      · first
          | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
      · first
          | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : e.length ≠ 0 := (by word); exact qpPmBatch_idX rc nv _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn')
               | exact qpPmBatch_id0 rc nv _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn')
      have key := qpPmBatch_loopEnd rc nv5 us.len hul' Hnv5
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        rw [← hM] at key
        rw [← hM] at Hif ⊢
        subst hrc
        wp_apply (wp_StoreInt32 _ _)
        iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ from Std.LawfulSet.empty_subset)
        iintro Hclose
        inext
        iexists _
        iframe sizeCache
        iintro sizeCache
        imod Hclose with -
        imodintro
        wp_auto
        iapply HΦ
        iexists _
        isplitl [state Sender Messages Id unknownFields sizeCache HUs HS]
        · unfold qpPmBatchOwnP
          iexists (raxos.replica.src.ProposerMessage_ClientBatch.mk st _ us _ _ _)
          isplitl [state Sender Messages Id unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold qpPmBatchSubFresh
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)

end proof

end EtcdGrove
end Perennial
