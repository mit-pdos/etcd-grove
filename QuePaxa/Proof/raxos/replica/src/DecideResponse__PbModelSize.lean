/-
The proof of `QuePaxa/Spec/raxos/replica/src/DecideResponse__PbModelSize.lean` (`Decisions`', the elements
`ClientBatch`es): a range loop over `ClientBatches` (`PbEncLoop.lean`'s `sizeStep`): each element's size by
`DecideResponse_ClientBatch`'s `PbModelSize(cached)` (under its witness when cached), the running sum
`qpDrBatchRepSize` of the elements so far, and, uncached, their witnesses collected; the cache stored into the
level's invariant (frozen) or struct (owned).
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.replica.src.DecideResponse__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.DecideResponse_ClientBatch__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -10.8% of this module's CPU (2026-12-24; notes/STATUS.md, "Build performance (2026-12-24)").
set_option abstractBullets 20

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

instance qpDecResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpDecResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem qpDecResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its elements' witnesses. -/
theorem qpDecRespFresh_split (l : Loc) (c : QpDecRespC) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[raxos.replica.src.DecideResponse, go!"ClientBatches"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpDecRespFresh l c else True) -∗
      (if fr then guardF (qpDecRespSize c) (pbFresh raxos.replica.src.DecideResponse l c.uf (qpDecRespSize c)) else True) ∗
      (if fr then qpDecRespSubFresh ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold qpDecRespFresh
    iintro #HP #HS ⟨#Hpf, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem qpDecRespSubFresh_kv (ps : List Loc) (c : QpDecRespC) (j : Nat) (p : Loc) (k : QpDrBatchC)
    (hp : ps[j]? = some p) (hk : c.batches[j]? = some k) (fr : Bool) :
    (if fr then qpDecRespSubFresh (GF := GF) ps c else True) ⊢ (if fr then guardF (qpDrBatchSize k) (qpDrBatchFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpDecRespSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpDrBatchSize b) (qpDrBatchFresh (GF := GF) a b)) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem qpDrBatchFresh_acc_step (ps : List Loc) (ks : List QpDrBatchC) (j : Nat) (p : Loc) (k : QpDrBatchC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpDrBatchSize e) (qpDrBatchFresh (GF := GF) q e)) -∗
      (⌜P⌝ -∗ guardF (qpDrBatchSize k) (qpDrBatchFresh p k)) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), guardF (qpDrBatchSize e) (qpDrBatchFresh q e)) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem qpDrBatchRecSize_of_mem_le (ks : List QpDrBatchC) (j : Nat) (k : QpDrBatchC) (hk : ks[j]? = some k) :
    qpDrBatchRecSize k ≤ qpDrBatchRepSize ks :=
  qpDrBatchRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem qpDrBatchRepSize_take_le (ks : List QpDrBatchC) (j : Nat) : qpDrBatchRepSize (ks.take j) ≤ qpDrBatchRepSize ks := by
  unfold qpDrBatchRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: none (no field before `ClientBatches`). -/
abbrev qpDecRespPre (_c : QpDecRespC) : Nat := 0

theorem qpDecRespSize_eq (c : QpDecRespC) :
    qpDecRespSize c = qpDecRespPre c + qpDrBatchRepSize c.batches + c.uf.length := by
  unfold qpDecRespSize qpDecRespPre; omega

/-- One element's size added to the running sum. -/
theorem qpDecResp_loopStep (c : QpDecRespC) (j : Nat) (k : QpDrBatchC) (hk : c.batches[j]? = some k)
    (nv kw : w64) (hn : qpDecRespSize c < 2 ^ 63 → sint.Z nv = (qpDecRespPre c + qpDrBatchRepSize (c.batches.take j) : Nat))
    (hkw : qpDrBatchSize k < 2 ^ 63 → sint.Z kw = qpDrBatchSize k) :
    qpDecRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (qpDecRespPre c + qpDrBatchRepSize (c.batches.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpDrBatchRepSize_take_le c.batches (j + 1)
  rw [qpDrBatchRepSize_take_succ c.batches j k hk] at hle ⊢
  have hs := qpDecRespSize_eq c
  have hkr : qpDrBatchRecSize k = 1 + varintSize (qpDrBatchSize k) + qpDrBatchSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((qpDecRespPre c + qpDrBatchRepSize (c.batches.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem qpDecResp_loopEnd (c : QpDecRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : qpDecRespSize c < 2 ^ 63 → sint.Z nv = (qpDecRespPre c + qpDrBatchRepSize c.batches : Nat)) :
    qpDecRespSize c < 2 ^ 63 → sint.Z (nv + L) = qpDecRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [qpDecRespSize_eq] at hb; omega)]
  rw [qpDecRespSize_eq]
  push_cast; omega

/-- The size before the loop. -/
theorem qpDecResp_pre0 (u : List w8) (ks : List QpDrBatchC) :
    sint.Z (W64 0) = (qpDecRespPre ⟨ks, u⟩ + qpDrBatchRepSize (ks.take 0) : Nat) := by
  simp [qpDecRespPre, qpDrBatchRepSize]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxDecideResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpDecRespRoC_cells l c $$ Hro
  iunfold qpDecRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold qpDecRespSubs at Hsubs
  icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := qpDecRespFresh_split l c ss ps fr $$ HP HS Hfr
  ihave Hpf := guardF_ite fr (qpDecRespSize c) (pbFresh raxos.replica.src.DecideResponse l c.uf (qpDecRespSize c)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.DecideResponse l c.uf (qpDecRespSize c)
    (fr && decide (qpDecRespSize c < 2 ^ 63)) $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.DecideResponse l c.uf γ sc o (qpDecRespSize c)
    (fr && decide (qpDecRespSize c < 2 ^ 63)) $$ Ho Hset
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
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- the size: each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨ks, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.batches = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpDrBatchSize e) (qpDrBatchFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpDecRespSize rc < 2 ^ 63 →
          sint.Z nv = (qpDecRespPre rc + qpDrBatchRepSize (rc.batches.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      exact qpDecResp_pre0 u ks
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDrBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpDecRespSubFresh_kv ps _ j p en hp hen fr $$ Hsf
      ihave #Hxf := guardF_ite fr (qpDrBatchSize en) (qpDrBatchFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en _ (fr && decide (qpDrBatchSize en < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpDecRespSize rc < 2 ^ 63 → qpDrBatchSize en < 2 ^ 63 := by
        intro hb
        have := qpDrBatchRecSize_of_mem_le rc.batches j en hen'
        rw [qpDecRespSize_eq] at hb
        unfold qpDrBatchRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpDrBatchFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxg)
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpDecResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr (hcf rfl) hb)) hb | exact Hkw trivial hb | exact Hkw hb)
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
      have hrk : rc.batches = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpDecRespSize rc < 2 ^ 63 → sint.Z nv = (qpDecRespPre rc + qpDrBatchRepSize rc.batches : Nat) := by
        rw [hrk]; exact Hn
      have key := qpDecResp_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set raxos.replica.src.DecideResponse l _ γ sc' o' _ _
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
            | (unfold qpDecRespFresh
               isplitl [Hrf]
               · iapply guardF_intro
                 iintro %h1
                 unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact h1
               iexists _, _
               iframe HP HS
               unfold qpDecRespSubFresh
               iapply Hacc
               ipureintro; first | rfl | trivial)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem qpDecRespOwnPre_split (sc : w32) (ps : List Loc) (c : QpDecRespC) (cached : Bool) :
    (if cached then ⌜qpDecRespSize c < 2 ^ 63 → sc = cacheStore (qpDecRespSize c)⌝ ∗ qpDecRespSubFresh (GF := GF) ps c
      else True) ⊢
      ⌜cached = true → qpDecRespSize c < 2 ^ 63 → sc = cacheStore (qpDecRespSize c)⌝ ∗
        (if cached then qpDecRespSubFresh ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem QpxDecideResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxDecideResponse_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxDecideResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := qpDecRespOwnPre_split sc ps c cached $$ Hpre
  iunfold qpDecRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, S, us, SS⟩
  simp only at hss hsc Hul ⊢
  subst SS S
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
    · unfold qpDecRespOwnP
      iexists (raxos.replica.src.DecideResponse.mk st _ us ss)
      isplitl [state ClientBatches unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      iframe Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := hsc hsz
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
    · iexact Hsf
  -- the size: each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨ks, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.batches = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpDrBatchSize e) (qpDrBatchFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpDecRespSize rc < 2 ^ 63 →
          sint.Z nv = (qpDecRespPre rc + qpDrBatchRepSize (rc.batches.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      refine ⟨by omega, ?_⟩
      intro hb
      subst hrc
      exact qpDecResp_pre0 u ks
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpDrBatchRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | (ihave #Hxg := qpDecRespSubFresh_kv ps _ j p en hp hen _ $$ Hsf
           ihave #Hxf := guardF_ite _ (qpDrBatchSize en) (qpDrBatchFresh p en) $$ Hxg)
        | (ihave #Hsf' := Hsf
           iunfold qpDecRespSubFresh at Hsf'
           icases Hsf' with #H
           ihave #Hxg := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpDrBatchSize b) (qpDrBatchFresh (GF := GF) a b)) hp hen) $$ H
           ihave #Hxt := qpDecResp_iteT _ $$ Hxg
           ihave #Hxf := guardF_ite true (qpDrBatchSize en) (qpDrBatchFresh p en) $$ Hxt)
        | ihave #Hxf := qpDecResp_iteF (qpDrBatchFresh (GF := GF) p en)
      first
        | wp_apply (wp_SlotSize p en true (true && decide (qpDrBatchSize en < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
        | wp_apply (wp_SlotSize p en false false (fun h => by cases h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpDecRespSize rc < 2 ^ 63 → qpDrBatchSize en < 2 ^ 63 := by
        intro hb
        have := qpDrBatchRecSize_of_mem_le rc.batches j en hen'
        rw [qpDecRespSize_eq] at hb
        unfold qpDrBatchRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpDrBatchFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
          | iexact Hxg
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpDecResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr rfl hb)) hb | exact Hkw trivial hb | exact Hkw hb)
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
      have hrk : rc.batches = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpDecRespSize rc < 2 ^ 63 → sint.Z nv = (qpDecRespPre rc + qpDrBatchRepSize rc.batches : Nat) := by
        rw [hrk]; exact Hn
      have key := qpDecResp_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state ClientBatches unknownFields sizeCache HUs HS]
        · unfold qpDecRespOwnP
          iexists (raxos.replica.src.DecideResponse.mk st _ us _)
          isplitl [state ClientBatches unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, Huf⟩
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · first
            | iexact Hsf
            | (unfold qpDecRespSubFresh
               iapply Hacc
               ipureintro; first | rfl | trivial)

end proof

end EtcdGrove
end Perennial
