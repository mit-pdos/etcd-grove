/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseLeasesResponse__PbModelSize.lean`: as
`DeleteRangeResponse`'s without its varint (the `Header` by its own `PbModelSize(cached)`, under its witness
when cached), then a range loop over `Leases` (as `raftpb.ConfChangeV2`'s, `PbEncLoop.lean`'s
`sizeStep`): each element's size by `LeaseStatus`'s `PbModelSize(cached)` (under its witness when cached),
the running sum `leaseStatusRepSize` of the elements so far, and, uncached, their witnesses collected; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseLeasesResponse__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseStatus__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Proof.go_etcd_io.raft.v3.PbEncLoop

@[expose] public section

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
variable [models_lab.pbcodec.Assumptions]

instance leaseLeasesResp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem leaseLeasesResp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem leaseLeasesResp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem leaseLeasesRespFresh_split (l : Loc) (c : LeaseLeasesRespC) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.LeaseLeasesResponse, go!"Header"] ↦□ ph : IProp GF) -∗
      l.[etcdserverpb.LeaseLeasesResponse, go!"Leases"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then leaseLeasesRespFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.LeaseLeasesResponse l c.uf (leaseLeasesRespSize c) else True) ∗
      (if fr then leaseLeasesRespSubFresh ph ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold leaseLeasesRespFresh
    iintro #HH #HP #HS ⟨#Hpf, %ph', %ss', %ps', #HH', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH HH'
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e1 e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem leaseLeasesRespSubFresh_hdr (ph : Loc) (ps : List Loc) (h : HdrC) (ks : List LeaseStatusC)
    (u : List w8) (fr : Bool) :
    (if fr then leaseLeasesRespSubFresh (GF := GF) ph ps ⟨some h, ks, u⟩ else True) ⊢
      (if fr then hdrFresh ph h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseLeasesRespSubFresh; iintro ⟨H, -⟩; iexact H

theorem leaseLeasesRespSubFresh_kv (ph : Loc) (ps : List Loc) (c : LeaseLeasesRespC) (j : Nat) (p : Loc) (k : LeaseStatusC)
    (hp : ps[j]? = some p) (hk : c.leases[j]? = some k) (fr : Bool) :
    (if fr then leaseLeasesRespSubFresh (GF := GF) ph ps c else True) ⊢ (if fr then leaseStatusFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseLeasesRespSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseStatusFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem leaseStatusFresh_acc_step (ps : List Loc) (ks : List LeaseStatusC) (j : Nat) (p : Loc) (k : LeaseStatusC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → leaseStatusSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, leaseStatusFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ leaseStatusFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), leaseStatusFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem leaseStatusRecSize_of_mem_le (ks : List LeaseStatusC) (j : Nat) (k : LeaseStatusC) (hk : ks[j]? = some k) :
    leaseStatusRecSize k ≤ leaseStatusRepSize ks :=
  leaseStatusRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem leaseStatusRepSize_take_le (ks : List LeaseStatusC) (j : Nat) : leaseStatusRepSize (ks.take j) ≤ leaseStatusRepSize ks := by
  unfold leaseStatusRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: `Header`'s part. -/
abbrev leaseLeasesRespPre (c : LeaseLeasesRespC) : Nat := EtcdPb.optLenSize (c.header.map hdrSize)

theorem leaseLeasesRespSize_eq (c : LeaseLeasesRespC) :
    leaseLeasesRespSize c = leaseLeasesRespPre c + leaseStatusRepSize c.leases + c.uf.length := rfl

/-- One element's size added to the running sum. -/
theorem leaseLeasesResp_loopStep (c : LeaseLeasesRespC) (j : Nat) (k : LeaseStatusC) (hk : c.leases[j]? = some k)
    (nv kw : w64) (hn : leaseLeasesRespSize c < 2 ^ 63 → sint.Z nv = (leaseLeasesRespPre c + leaseStatusRepSize (c.leases.take j) : Nat))
    (hkw : leaseStatusSize k < 2 ^ 63 → sint.Z kw = leaseStatusSize k) :
    leaseLeasesRespSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (leaseLeasesRespPre c + leaseStatusRepSize (c.leases.take (j + 1)) : Nat) := by
  intro hb
  have hle := leaseStatusRepSize_take_le c.leases (j + 1)
  rw [leaseStatusRepSize_take_succ c.leases j k hk] at hle ⊢
  have hs := leaseLeasesRespSize_eq c
  have hkr : leaseStatusRecSize k = 1 + varintSize (leaseStatusSize k) + leaseStatusSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((leaseLeasesRespPre c + leaseStatusRepSize (c.leases.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem leaseLeasesResp_loopEnd (c : LeaseLeasesRespC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : leaseLeasesRespSize c < 2 ^ 63 → sint.Z nv = (leaseLeasesRespPre c + leaseStatusRepSize c.leases : Nat)) :
    leaseLeasesRespSize c < 2 ^ 63 → sint.Z (nv + L) = leaseLeasesRespSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [leaseLeasesRespSize_eq] at hb; omega)]
  rw [leaseLeasesRespSize_eq]
  push_cast; omega

/-- The size before the loop, in each of its two forms. -/
theorem leaseLeasesResp_pre0 (u : List w8) (ks : List LeaseStatusC) :
    sint.Z (W64 0) = (leaseLeasesRespPre ⟨none, ks, u⟩ + leaseStatusRepSize (ks.take 0) : Nat) := by
  simp [leaseLeasesRespPre, EtcdPb.optLenSize, leaseStatusRepSize]

theorem leaseLeasesResp_preH (h : HdrC) (u : List w8) (ks : List LeaseStatusC) (k1 : w64)
    (hk1 : sint.Z k1 = hdrSize h) (hb : leaseLeasesRespSize ⟨some h, ks, u⟩ < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat k1) : Int) + k1) =
      (leaseLeasesRespPre ⟨some h, ks, u⟩ + leaseStatusRepSize (ks.take 0) : Nat) := by
  rw [leaseLeasesRespSize_eq] at hb
  simp only [leaseLeasesRespPre, EtcdPb.optLenSize, Option.map_some] at hb ⊢
  rw [sizeStep (W64 0) k1 0 (hdrSize h) rfl hk1 (by omega)]
  simp [leaseStatusRepSize]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseLeasesResponse.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_LeaseStatusSize : LeaseStatus.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseLeasesResponse.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := leaseLeasesRespRoC_cells l c $$ Hro
  iunfold leaseLeasesRespRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold leaseLeasesRespSubs at Hsubs
  icases Hsubs with ⟨%ph, %ss, %ps, #HH, #HP, #HS, #Hh, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := leaseLeasesRespFresh_split l c ph ss ps fr $$ HH HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.LeaseLeasesResponse l c.uf (leaseLeasesRespSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.LeaseLeasesResponse l c.uf γ sc o (leaseLeasesRespSize c) fr $$ Ho Hset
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
  -- the size: `Header`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, ks, u⟩
  all_goals simp only [optHdr] at Huf Hul Hll ⊢
  -- `Header`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto)
    | (ihave %Hphn : ⌜ph ≠ null⌝ $$ [Hh]
       · iunfold hdrRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave Hhf := leaseLeasesRespSubFresh_hdr ph ps _ _ _ fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_HdrSize ph _ _ fr) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.leases = ks ∧ leaseLeasesRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, leaseStatusFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜leaseLeasesRespSize rc < 2 ^ 63 →
          sint.Z nv = (leaseLeasesRespPre rc + leaseStatusRepSize (rc.leases.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
        | exact leaseLeasesResp_pre0 u ks
        | exact leaseLeasesResp_preH _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr (hcf rfl))
            (by rw [leaseLeasesRespSize_eq] at hb; simp [leaseLeasesRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseStatusRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := leaseLeasesRespSubFresh_kv _ ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_LeaseStatusSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.leases[j]? = some en := by subst hrc; exact hen
      have hkb : leaseLeasesRespSize rc < 2 ^ 63 → leaseStatusSize en < 2 ^ 63 := by
        intro hb
        have := leaseStatusRecSize_of_mem_le rc.leases j en hen'
        rw [leaseLeasesRespSize_eq] at hb
        unfold leaseStatusRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (leaseStatusFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseLeasesResp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.leases = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : leaseLeasesRespSize rc < 2 ^ 63 → sint.Z nv = (leaseLeasesRespPre rc + leaseStatusRepSize rc.leases : Nat) := by
        rw [hrk]; exact Hn
      have key := leaseLeasesResp_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set etcdserverpb.LeaseLeasesResponse l _ γ sc' o' _ _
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
            | (unfold leaseLeasesRespFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _, _
               iframe HH HP HS
               unfold leaseLeasesRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc.2
                      rw [leaseLeasesRespSize_eq] at this
                      simp only [leaseLeasesRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | exact ⟨trivial, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2))

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem leaseLeasesRespOwnPre_split (sc : w32) (ph : Loc) (ps : List Loc) (c : LeaseLeasesRespC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (leaseLeasesRespSize c)⌝ ∗ leaseLeasesRespSubFresh (GF := GF) ph ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (leaseLeasesRespSize c)⌝ ∗
        (if cached then leaseLeasesRespSubFresh ph ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem LeaseLeasesResponse.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_HdrSize : ResponseHeader.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_LeaseStatusSize : LeaseStatus.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseLeasesResponse.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ph ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := leaseLeasesRespOwnPre_split sc ph ps c cached $$ Hpre
  iunfold leaseLeasesRespOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hph, hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, PH, SS, us, S⟩
  simp only at hph hss hsc Hul ⊢
  subst PH SS S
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
    · unfold leaseLeasesRespOwnP
      iexists (etcdserverpb.LeaseLeasesResponse.mk st ph ss us _)
      isplitl [state Header Leases unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
  -- the size: `Header`'s, each element's, then the unknown fields'
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨_ | h, ks, u⟩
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
         | ihave #Hhf := leaseLeasesRespSubFresh_hdr ph ps _ _ _ _ _ $$ Hsf
         | (ihave #Hsf0 := Hsf
            iunfold leaseLeasesRespSubFresh at Hsf0
            icases Hsf0 with ⟨#H, -⟩
            ihave #Hhf := leaseLeasesResp_iteT _ $$ H)
         | ihave #Hhf := leaseLeasesResp_iteF (hdrFresh (GF := GF) ph h)
       wp_apply (wp_HdrSize ph h _ _) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto)
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.leases = ks ∧ leaseLeasesRespSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, leaseStatusFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜leaseLeasesRespSize rc < 2 ^ 63 →
          sint.Z nv = (leaseLeasesRespPre rc + leaseStatusRepSize (rc.leases.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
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
        | exact leaseLeasesResp_pre0 u ks
        | exact leaseLeasesResp_preH _ u ks k1 (Hk1 (by first | exact Or.inl rfl | exact Or.inr rfl)
            (by rw [leaseLeasesRespSize_eq] at hb; simp [leaseLeasesRespPre, EtcdPb.optLenSize] at hb; omega)) hb
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseStatusRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := leaseLeasesRespSubFresh_kv _ ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold leaseLeasesRespSubFresh at Hsf'
           icases Hsf' with ⟨-, #H⟩
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseStatusFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := leaseLeasesResp_iteT _ $$ H')
        | ihave #Hxf := leaseLeasesResp_iteF (leaseStatusFresh (GF := GF) p en)
      wp_apply (wp_LeaseStatusSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.leases[j]? = some en := by subst hrc; exact hen
      have hkb : leaseLeasesRespSize rc < 2 ^ 63 → leaseStatusSize en < 2 ^ 63 := by
        intro hb
        have := leaseStatusRecSize_of_mem_le rc.leases j en hen'
        rw [leaseLeasesRespSize_eq] at hb
        unfold leaseStatusRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (leaseStatusFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseLeasesResp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.leases = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : leaseLeasesRespSize rc < 2 ^ 63 → sint.Z nv = (leaseLeasesRespPre rc + leaseStatusRepSize rc.leases : Nat) := by
        rw [hrk]; exact Hn
      have key := leaseLeasesResp_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state Header Leases unknownFields sizeCache HUs HS]
        · unfold leaseLeasesRespOwnP
          iexists (etcdserverpb.LeaseLeasesResponse.mk st _ _ us _)
          isplitl [state Header Leases unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
            | (unfold leaseLeasesRespSubFresh
               simp only
               first
                 | (isplitl [Hhfr]
                    · iapply Hhfr
                      ipureintro
                      have := Hc
                      rw [leaseLeasesRespSize_eq] at this
                      simp only [leaseLeasesRespPre, EtcdPb.optLenSize, Option.map] at this
                      first | exact ⟨rfl, by omega⟩ | omega
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)
                 | (isplitr
                    · itrivial
                    · iapply Hacc
                      ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc))

end proof

end EtcdGrove
end Perennial
