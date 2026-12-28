/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/DeleteRangeResponse__PbModelSize.lean`: as
`CompactionResponse`'s (the `Header` by its own `PbModelSize(cached)`, under its witness when cached), then
`Deleted`'s varint, then a range loop over `PrevKvs` (as `raftpb.ConfChangeV2`'s, `PbEncLoop.lean`'s
`sizeStep`): each element's size by `KeyValue`'s `PbModelSize(cached)` (under its witness when cached),
the running sum `kvRepSize` of the elements so far, and, uncached, their witnesses collected; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.DeleteRangeResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.mvccpb.KeyValue__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

-- Build speed: the unused-variables linter cost 0.8s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [package_sem' : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance delRangeResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem delRangeResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem delRangeResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem delRangeRespFresh_split (l : Loc) (c : DelRangeRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then delRangeRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.DeleteRangeResponse l c.uf (delRangeRespSize c) else True) ∗
      (if fr then delRangeRespSubFresh ph ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold delRangeRespFresh
    iintro #HH #HP #HS ⟨#Hpf, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem delRangeRespSubFresh_hdr (ph : Loc) (ps : List Loc) (h : HdrC) (x : w64) (ks : List KvC)
    (u : List w8) (fr : Bool) :
    (if fr then delRangeRespSubFresh (GF := GF) ph ps ⟨some h, x, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold delRangeRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem delRangeRespSubFresh_kv (ph : Loc) (ps : List Loc) (c : DelRangeRespC) (j : Nat) (p : Loc) (k : KvC)
    (hp : ps[j]? = some p) (hk : c.prevKvs[j]? = some k) (fr : Bool) :
    (if fr then delRangeRespSubFresh (GF := GF) ph ps c else True) ⊢ (if fr then kvFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold delRangeRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem kvFresh_acc_step (ps : List Loc) (ks : List KvC) (j : Nat) (p : Loc) (k : KvC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → kvSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, kvFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ kvFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), kvFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem kvRecSize_of_mem_le (ks : List KvC) (j : Nat) (k : KvC) (hk : ks[j]? = some k) :
    kvRecSize k ≤ kvRepSize ks :=
  kvRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem kvRepSize_take_le (ks : List KvC) (j : Nat) : kvRepSize (ks.take j) ≤ kvRepSize ks := by
  unfold kvRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: `Header`'s and `Deleted`'s parts. -/
abbrev delRangeRespPre (c : DelRangeRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize) + varSize c.deleted

theorem delRangeRespSize_eq (c : DelRangeRespC) :
    delRangeRespSize c = delRangeRespPre c + kvRepSize c.prevKvs + c.uf.length := rfl

/-- One element's size added to the running sum. -/
theorem delRangeResp_loopStep (c : DelRangeRespC) (j : Nat) (k : KvC) (hk : c.prevKvs[j]? = some k)
    (nv kw : w64) (hn : delRangeRespSize c < 2 ^ 63 → sint.Z nv = (delRangeRespPre c + kvRepSize (c.prevKvs.take j) : Nat))
    (hkw : kvSize k < 2 ^ 63 → sint.Z kw = kvSize k) :
    delRangeRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (delRangeRespPre c + kvRepSize (c.prevKvs.take (j + 1)) : Nat) := by
  intro hb
  have hle := kvRepSize_take_le c.prevKvs (j + 1)
  rw [kvRepSize_take_succ c.prevKvs j k hk] at hle ⊢
  have hs := delRangeRespSize_eq c
  have hkr : kvRecSize k = 1 + varintSize (kvSize k) + kvSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((delRangeRespPre c + kvRepSize (c.prevKvs.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem delRangeResp_loopEnd (c : DelRangeRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : delRangeRespSize c < 2 ^ 63 → sint.Z nv = (delRangeRespPre c + kvRepSize c.prevKvs : Nat)) :
    delRangeRespSize c < 2 ^ 63 → sint.Z (nv + L) = delRangeRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [delRangeRespSize_eq] at hb; omega)]
  rw [delRangeRespSize_eq]
  push_cast; omega

/-- The size before the loop, in each of its four forms. -/
theorem delRangeResp_pre0 (u : List w8) (ks : List KvC) :
    sint.Z (W64 0) = (delRangeRespPre ⟨none, W64 0, ks, u⟩ + kvRepSize (ks.take 0) : Nat) := by
  simp [delRangeRespPre, EtcdPb.optLenSize, varSize, kvRepSize]

theorem delRangeResp_preH (h : HdrC) (u : List w8) (ks : List KvC) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : delRangeRespSize ⟨some h, W64 0, ks, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) =
      (delRangeRespPre ⟨some h, W64 0, ks, u⟩ + kvRepSize (ks.take 0) : Nat) := by
  rw [delRangeRespSize_eq] at hb
  simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp [varSize, kvRepSize]

theorem delRangeResp_preD (oh : Option HdrC) (x : w64) (hx : ¬ x = W64 0) (u : List w8) (ks : List KvC)
    (nv : w64) (hn : sint.Z nv = (EtcdPb.optLenSize (oh.map hdrSize) : Nat))
    (hb : delRangeRespSize ⟨oh, x, ks, u⟩ < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (delRangeRespPre ⟨oh, x, ks, u⟩ + kvRepSize (ks.take 0) : Nat) := by
  have hx' : ¬ x = 0 := hx
  rw [delRangeRespSize_eq] at hb
  simp only [delRangeRespPre, varSize, hx', ite_false] at hb ⊢
  rw [sizeStep1 nv x _ hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  simp [kvRepSize, show (uint.Z x).toNat = uint.nat x from rfl]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem DeleteRangeResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    DeleteRangeResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := delRangeRespRoC_cells l c $$ Hro
  iunfold delRangeRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold delRangeRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HD, #HP, #HS, #Hh, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := delRangeRespFresh_split l c ph ss ps fr $$ HH HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.DeleteRangeResponse l c.uf (delRangeRespSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.DeleteRangeResponse l c.uf γ sc o (delRangeRespSize c) fr $$ Ho Hset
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
      obtain ⟨hsc, -⟩ := Hfsc (hcf rfl hsz)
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
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, ks, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := delRangeRespSubFresh_hdr ph ps _ _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `Deleted`
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_SizeVarint; try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.prevKvs = ks ∧ delRangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜delRangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (delRangeRespPre rc + kvRepSize (rc.prevKvs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      try have hfr' := hcf rfl hb
      first
        | exact delRangeResp_pre0 u ks
        | exact delRangeResp_preH _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr hfr')
            (by rw [delRangeRespSize_eq] at hb; simp [delRangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact delRangeResp_preD none x (by assumption) u ks (W64 0) (by simp [EtcdPb.optLenSize]) hb
        | exact delRangeResp_preD (some _) x (by assumption) u ks _
            (by
              rw [delRangeRespSize_eq] at hb
              simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
              rw [sizeStep (W64 0) k1 0 _ rfl
                (Hk1 (by first | exact Or.inl rfl | exact Or.inr hfr') (by omega)) (by omega)]
              simp) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := delRangeRespSubFresh_kv _ ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.prevKvs[j]? = some en := by subst hrc; exact hen
      have hkb : delRangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := kvRecSize_of_mem_le rc.prevKvs j en hen'
        rw [delRangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl (by rw [← hrc]; exact h.2); subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      intro hT
      try have hfr' := hcf rfl (by rw [← hrc]; exact hT)
      exact delRangeResp_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr hfr') hb | exact Hkw trivial hb | exact Hkw hb) hT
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
      have hrk : rc.prevKvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : delRangeRespSize rc < 2 ^ 63 → sint.Z nv = (delRangeRespPre rc + kvRepSize rc.prevKvs : Nat) := by
        rw [hrk]; exact Hn
      have key := delRangeResp_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set etcdserverpb.DeleteRangeResponse l _ γ sc' o' _ _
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
            | (unfold delRangeRespFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _, _
               iframe HH HP HS
               unfold delRangeRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc.2
                      rw [delRangeRespSize_eq] at this
                      simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem delRangeRespOwnPre_split (sc : w32) (ph : Loc) (ps : List Loc) (c : DelRangeRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (delRangeRespSize c)⌝ ∗ delRangeRespSubFresh (GF := GF) ph ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (delRangeRespSize c)⌝ ∗
        (if cached then delRangeRespSubFresh ph ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem DeleteRangeResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    DeleteRangeResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := delRangeRespOwnPre_split sc ph ps c cached $$ Hpre
  iunfold delRangeRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hdl, hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, DL, SS, us, S⟩
  simp only at hph hdl hss hsc Hul ⊢
  subst PH DL SS S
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
    · unfold delRangeRespOwnP
      iexists (etcdserverpb.DeleteRangeResponse.mk st ph c.deleted ss us _)
      isplitl [state Header Deleted PrevKvs unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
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
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, ks, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | ihave #Hhf := delRangeRespSubFresh_hdr ph ps _ _ _ _ _ $$ Hsf
         | (ihave #Hsf0 := Hsf
            iunfold delRangeRespSubFresh at Hsf0
            icases Hsf0 with ⟨#H, -⟩
            ihave #Hhf := delRangeResp_iteT _ $$ H)
         | ihave #Hhf := delRangeResp_iteF (hdrFresh (GF := GF) ph h)
       wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `Deleted`
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_SizeVarint; try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.prevKvs = ks ∧ delRangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜delRangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (delRangeRespPre rc + kvRepSize (rc.prevKvs.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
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
      first
        | exact delRangeResp_pre0 u ks
        | exact delRangeResp_preH _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl)
            (by rw [delRangeRespSize_eq] at hb; simp [delRangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact delRangeResp_preD none x (by assumption) u ks (W64 0) (by simp [EtcdPb.optLenSize]) hb
        | exact delRangeResp_preD (some _) x (by assumption) u ks _
            (by
              rw [delRangeRespSize_eq] at hb
              simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
              rw [sizeStep (W64 0) k1 0 _ rfl
                (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl) (by omega)) (by omega)]
              simp) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := delRangeRespSubFresh_kv _ ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold delRangeRespSubFresh at Hsf'
           icases Hsf' with ⟨-, #H⟩
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := delRangeResp_iteT _ $$ H')
        | ihave #Hxf := delRangeResp_iteF (kvFresh (GF := GF) p en)
      wp_apply (wp_KvSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.prevKvs[j]? = some en := by subst hrc; exact hen
      have hkb : delRangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := kvRecSize_of_mem_le rc.prevKvs j en hen'
        rw [delRangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact delRangeResp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.prevKvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : delRangeRespSize rc < 2 ^ 63 → sint.Z nv = (delRangeRespPre rc + kvRepSize rc.prevKvs : Nat) := by
        rw [hrk]; exact Hn
      have key := delRangeResp_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state Header Deleted PrevKvs unknownFields sizeCache HUs HS]
        · unfold delRangeRespOwnP
          iexists (etcdserverpb.DeleteRangeResponse.mk st _ _ _ us _)
          isplitl [state Header Deleted PrevKvs unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, Huf⟩
          simp only [optHdr]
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
            | (unfold delRangeRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc
                      rw [delRangeRespSize_eq] at this
                      simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc))

set_option maxHeartbeats 400000000 in
/-- `specHdrLent`: `wp_proof`'s uncached walk, the header by its `specLent`, the store by
`pbCacheSt_store_lent` over the whole lent reply (`delRangeRespLent_cells`). -/
theorem DeleteRangeResponse.PbModelSize.wp_proofHdrLent
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSizeLent : ResponseHeader.PbModelSize.specLent (GF := GF) (hG := hG))
    (wp_KvSize : mvccpb.KeyValue.PbModelSize.spec (GF := GF) (hG := hG)) :
    DeleteRangeResponse.PbModelSize.specHdrLent (GF := GF) (hG := hG) := by
  intro l c dqI dqR
  wp_start as Hlent
  iunfold delRangeRespLent at Hlent
  icases Hlent with ⟨%Hl, Hsubs, #Hpb, %Huf⟩
  iunfold delRangeRespSubsLent at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HD, #HP, #HS, Hh, #Hks⟩
  ihave #Hpb' := Hpb
  iunfold pbMsg at Hpb'
  icases Hpb' with ⟨⟨%γ, #Hinv⟩, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  ihave #Hsf : iprop(True) $$ []
  · itrivial
  wp_auto; simp only [decide_eq_false Hl]; wp_auto
  -- the size: `Header`'s, `Deleted`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, x, ks, u⟩
  all_goals simp only [optHdrLent] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       try wp_auto
       try simp only [Hph, decide_true, Bool.not_true]
       try wp_auto)
    | (iunfold hdrLent at Hh
       icases Hh with ⟨%Hphn, Hhr⟩
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSizeLent ph _ dqI dqR) $$ [$Hpkg Hhr] as %k1 ⟨%Hk1L, Hh⟩
       · iunfold hdrLent
         isplitr
         · ipureintro; exact Hphn
         iexact Hhr
       have Hk1 := fun (_ : false = false ∨ false = true) => Hk1L
       wp_apply wp_SizeVarint
       try wp_auto)
  -- `Deleted`
  all_goals wp_if_destruct
  all_goals (try (wp_apply wp_SizeVarint; try wp_auto))
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.prevKvs = ks ∧ delRangeRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, kvFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜delRangeRespSize rc < 2 ^ 63 →
          sint.Z nv = (delRangeRespPre rc + kvRepSize (rc.prevKvs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      first
        | exact delRangeResp_pre0 u ks
        | exact delRangeResp_preH _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
            (by rw [delRangeRespSize_eq] at hb; simp [delRangeRespPre, EtcdPb.optLenSize] at hb; omega)) hb
        | exact delRangeResp_preD none x (by assumption) u ks (W64 0) (by simp [EtcdPb.optLenSize]) hb
        | exact delRangeResp_preD (some _) x (by assumption) u ks _
            (by
              rw [delRangeRespSize_eq] at hb
              simp only [delRangeRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
              rw [sizeStep (W64 0) k1 0 _ rfl
                (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl)) (by omega)) (by omega)]
              simp) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => kvRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf : iprop(if false = true then kvFresh p en else True) $$ []
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_KvSize p en _ false) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.prevKvs[j]? = some en := by subst hrc; exact hen
      have hkb : delRangeRespSize rc < 2 ^ 63 → kvSize en < 2 ^ 63 := by
        intro hb
        have := kvRecSize_of_mem_le rc.prevKvs j en hen'
        rw [delRangeRespSize_eq] at hb
        unfold kvRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (kvFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact delRangeResp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.prevKvs = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : delRangeRespSize rc < 2 ^ 63 → sint.Z nv = (delRangeRespPre rc + kvRepSize rc.prevKvs : Nat) := by
        rw [hrk]; exact Hn
      have key := delRangeResp_loopEnd rc nv us.len hul' Hn'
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
        first
          | imod pbCacheSt_store_lent etcdserverpb.DeleteRangeResponse l _ γ sc' o' _ _
              (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
                (key hsz)) _ _ (delRangeRespLent_cells l dqI dqR _)
              $$ Ho [Hh] with ⟨HR, %o'', Ho⟩
          | imod pbCacheSt_store_lent etcdserverpb.DeleteRangeResponse l _ γ sc' o' _ _
              (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
                (key hsz)) _ _ (delRangeRespLent_cells l dqI dqR _)
              $$ Ho [] with ⟨HR, %o'', Ho⟩
        · iunfold delRangeRespLent
          isplitr
          · ipureintro; exact Hl
          isplitl
          · iunfold delRangeRespSubsLent
            simp only [optHdrLent]
            iexists _, _, _
            iframe HH HD HP HS Hks
            all_goals first | iexact Hh | (ipureintro; first | assumption | rfl | trivial) | skip
          isplitr
          · iexact Hpb
          · ipureintro; exact Huf
        imod Hclose $$ [Hst Hsc Ho] with -
        · inext; iexists st', _, o''; iframe
        imodintro
        wp_auto
        iapply HΦ
        iframe HR
        ipureintro; exact key


end proof

end EtcdGrove
end Perennial
