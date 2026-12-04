/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/LeaseCheckpointRequest__PbModelSize.lean`: as
`LeaseLeasesResponse`'s without its `Header`: a range loop over `Checkpoints` (as `raftpb.ConfChangeV2`'s, `PbEncLoop.lean`'s
`sizeStep`): each element's size by `LeaseCheckpoint`'s `PbModelSize(cached)` (under its witness when cached),
the running sum `leaseCheckpointRepSize` of the elements so far, and, uncached, their witnesses collected; the cache
stored into the level's invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpointRequest__PbModelSize
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseCheckpoint__PbModelSize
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

instance leaseCheckpointReq_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem leaseCheckpointReq_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem leaseCheckpointReq_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its sub-messages' witnesses. -/
theorem leaseCheckpointReqFresh_split (l : Loc) (c : LeaseCheckpointReqC) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[etcdserverpb.LeaseCheckpointRequest, go!"Checkpoints"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then leaseCheckpointReqFresh l c else True) -∗
      (if fr then pbFresh etcdserverpb.LeaseCheckpointRequest l c.uf (leaseCheckpointReqSize c) else True) ∗
      (if fr then leaseCheckpointReqSubFresh ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold leaseCheckpointReqFresh
    iintro #HP #HS ⟨#Hpf, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem leaseCheckpointReqSubFresh_kv (ps : List Loc) (c : LeaseCheckpointReqC) (j : Nat) (p : Loc) (k : LeaseCheckpointC)
    (hp : ps[j]? = some p) (hk : c.checkpoints[j]? = some k) (fr : Bool) :
    (if fr then leaseCheckpointReqSubFresh (GF := GF) ps c else True) ⊢ (if fr then leaseCheckpointFresh p k else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold leaseCheckpointReqSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseCheckpointFresh (GF := GF) a b) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem leaseCheckpointFresh_acc_step (ps : List Loc) (ks : List LeaseCheckpointC) (j : Nat) (p : Loc) (k : LeaseCheckpointC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) (hP : P → leaseCheckpointSize k < 2 ^ 63) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, leaseCheckpointFresh (GF := GF) q e) -∗
      (⌜P⌝ -∗ leaseCheckpointFresh p k) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), leaseCheckpointFresh q e) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem leaseCheckpointRecSize_of_mem_le (ks : List LeaseCheckpointC) (j : Nat) (k : LeaseCheckpointC) (hk : ks[j]? = some k) :
    leaseCheckpointRecSize k ≤ leaseCheckpointRepSize ks :=
  leaseCheckpointRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem leaseCheckpointRepSize_take_le (ks : List LeaseCheckpointC) (j : Nat) : leaseCheckpointRepSize (ks.take j) ≤ leaseCheckpointRepSize ks := by
  unfold leaseCheckpointRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

/-- The size before the loop: none (no field precedes `Checkpoints`). -/
abbrev leaseCheckpointReqPre (_c : LeaseCheckpointReqC) : Nat := 0

theorem leaseCheckpointReqSize_eq (c : LeaseCheckpointReqC) :
    leaseCheckpointReqSize c = leaseCheckpointReqPre c + leaseCheckpointRepSize c.checkpoints + c.uf.length := by
  simp [leaseCheckpointReqSize, leaseCheckpointReqPre]

/-- One element's size added to the running sum. -/
theorem leaseCheckpointReq_loopStep (c : LeaseCheckpointReqC) (j : Nat) (k : LeaseCheckpointC) (hk : c.checkpoints[j]? = some k)
    (nv kw : w64) (hn : leaseCheckpointReqSize c < 2 ^ 63 → sint.Z nv = (leaseCheckpointReqPre c + leaseCheckpointRepSize (c.checkpoints.take j) : Nat))
    (hkw : leaseCheckpointSize k < 2 ^ 63 → sint.Z kw = leaseCheckpointSize k) :
    leaseCheckpointReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (leaseCheckpointReqPre c + leaseCheckpointRepSize (c.checkpoints.take (j + 1)) : Nat) := by
  intro hb
  have hle := leaseCheckpointRepSize_take_le c.checkpoints (j + 1)
  rw [leaseCheckpointRepSize_take_succ c.checkpoints j k hk] at hle ⊢
  have hs := leaseCheckpointReqSize_eq c
  have hkr : leaseCheckpointRecSize k = 1 + varintSize (leaseCheckpointSize k) + leaseCheckpointSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((leaseCheckpointReqPre c + leaseCheckpointRepSize (c.checkpoints.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem leaseCheckpointReq_loopEnd (c : LeaseCheckpointReqC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : leaseCheckpointReqSize c < 2 ^ 63 → sint.Z nv = (leaseCheckpointReqPre c + leaseCheckpointRepSize c.checkpoints : Nat)) :
    leaseCheckpointReqSize c < 2 ^ 63 → sint.Z (nv + L) = leaseCheckpointReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [leaseCheckpointReqSize_eq] at hb; omega)]
  rw [leaseCheckpointReqSize_eq]
  push_cast; omega

/-- The size before the loop. -/
theorem leaseCheckpointReq_pre0 (u : List w8) (ks : List LeaseCheckpointC) :
    sint.Z (W64 0) = (leaseCheckpointReqPre ⟨ks, u⟩ + leaseCheckpointRepSize (ks.take 0) : Nat) := by
  simp [leaseCheckpointReqPre, leaseCheckpointRepSize]

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem LeaseCheckpointRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_LeaseCheckpointSize : LeaseCheckpoint.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseCheckpointRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := leaseCheckpointReqRoC_cells l c $$ Hro
  iunfold leaseCheckpointReqRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold leaseCheckpointReqSubs at Hsubs
  icases Hsubs with ⟨%ss, %ps, #HP, #HS, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := leaseCheckpointReqFresh_split l c ss ps fr $$ HP HS Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.LeaseCheckpointRequest l c.uf (leaseCheckpointReqSize c) fr $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.LeaseCheckpointRequest l c.uf γ sc o (leaseCheckpointReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨ks, u⟩
  all_goals (try simp only at Huf Hul Hll ⊢)
  all_goals try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.checkpoints = ks ∧ leaseCheckpointReqSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, leaseCheckpointFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜leaseCheckpointReqSize rc < 2 ^ 63 →
          sint.Z nv = (leaseCheckpointReqPre rc + leaseCheckpointRepSize (rc.checkpoints.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      exact leaseCheckpointReq_pre0 u ks
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseCheckpointRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxf := leaseCheckpointReqSubFresh_kv ps _ j p en hp hen fr $$ Hsf
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_LeaseCheckpointSize p en _ fr) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.checkpoints[j]? = some en := by subst hrc; exact hen
      have hkb : leaseCheckpointReqSize rc < 2 ^ 63 → leaseCheckpointSize en < 2 ^ 63 := by
        intro hb
        have := leaseCheckpointRecSize_of_mem_le rc.checkpoints j en hen'
        rw [leaseCheckpointReqSize_eq] at hb
        unfold leaseCheckpointRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (leaseCheckpointFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseCheckpointReq_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.checkpoints = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : leaseCheckpointReqSize rc < 2 ^ 63 → sint.Z nv = (leaseCheckpointReqPre rc + leaseCheckpointRepSize rc.checkpoints : Nat) := by
        rw [hrk]; exact Hn
      have key := leaseCheckpointReq_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set etcdserverpb.LeaseCheckpointRequest l _ γ sc' o' _ _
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
            | (unfold leaseCheckpointReqFresh
               isplitl [Hrf]
               · unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact Hc.2
               iexists _, _
               iframe HP HS
               unfold leaseCheckpointReqSubFresh
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc.2⟩ | exact ⟨trivial, Hc.2⟩ | exact Hc.2)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem leaseCheckpointReqOwnPre_split (sc : w32) (ps : List Loc) (c : LeaseCheckpointReqC) (cached : Bool) :
    (if cached then ⌜sc = cacheStore (leaseCheckpointReqSize c)⌝ ∗ leaseCheckpointReqSubFresh (GF := GF) ps c
      else True) ⊢
      ⌜cached = true → sc = cacheStore (leaseCheckpointReqSize c)⌝ ∗
        (if cached then leaseCheckpointReqSubFresh ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem LeaseCheckpointRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_LeaseCheckpointSize : LeaseCheckpoint.PbModelSize.spec (GF := GF) (hG := hG)) :
    LeaseCheckpointRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := leaseCheckpointReqOwnPre_split sc ps c cached $$ Hpre
  iunfold leaseCheckpointReqOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, SS, us, S⟩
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
    · unfold leaseCheckpointReqOwnP
      iexists (etcdserverpb.LeaseCheckpointRequest.mk st ss us _)
      isplitl [state Checkpoints unknownFields sizeCache]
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
  all_goals rcases c with ⟨ks, u⟩
  all_goals (try simp only at Huf Hul Hll ⊢)
  all_goals try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.checkpoints = ks ∧ leaseCheckpointReqSize rc < 2 ^ 63⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, leaseCheckpointFresh q e) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜leaseCheckpointReqSize rc < 2 ^ 63 →
          sint.Z nv = (leaseCheckpointReqPre rc + leaseCheckpointRepSize (rc.checkpoints.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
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
      exact leaseCheckpointReq_pre0 u ks
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseCheckpointRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | ihave #Hxf := leaseCheckpointReqSubFresh_kv ps _ j p en hp hen _ $$ Hsf
        | (ihave #Hsf' := Hsf
           iunfold leaseCheckpointReqSubFresh at Hsf'
           icases Hsf' with #H
           ihave #H' := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => leaseCheckpointFresh (GF := GF) a b) hp hen) $$ H
           ihave #Hxf := leaseCheckpointReq_iteT _ $$ H')
        | ihave #Hxf := leaseCheckpointReq_iteF (leaseCheckpointFresh (GF := GF) p en)
      wp_apply (wp_LeaseCheckpointSize p en _ _) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.checkpoints[j]? = some en := by subst hrc; exact hen
      have hkb : leaseCheckpointReqSize rc < 2 ^ 63 → leaseCheckpointSize en < 2 ^ 63 := by
        intro hb
        have := leaseCheckpointRecSize_of_mem_le rc.checkpoints j en hen'
        rw [leaseCheckpointReqSize_eq] at hb
        unfold leaseCheckpointRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (leaseCheckpointFresh_acc_step ps ks j p en _ hp hen (fun h => hkb h.2)) $$ Hacc
        iintro %h
        first
          | (iapply Hkwf; ipureintro; first | exact ⟨rfl, hkb h.2⟩ | exact ⟨trivial, hkb h.2⟩ | exact hkb h.2)
          | (simp only [↓reduceIte]; iexact Hxf)
      ipureintro
      refine ⟨hj, ?_⟩
      exact leaseCheckpointReq_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.checkpoints = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : leaseCheckpointReqSize rc < 2 ^ 63 → sint.Z nv = (leaseCheckpointReqPre rc + leaseCheckpointRepSize rc.checkpoints : Nat) := by
        rw [hrk]; exact Hn
      have key := leaseCheckpointReq_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state Checkpoints unknownFields sizeCache HUs HS]
        · unfold leaseCheckpointReqOwnP
          iexists (etcdserverpb.LeaseCheckpointRequest.mk st _ us _)
          isplitl [state Checkpoints unknownFields sizeCache]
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
        · iintro %Hc
          first
            | iexact Hsf
            | (unfold leaseCheckpointReqSubFresh
               iapply Hacc
               ipureintro; first | exact ⟨rfl, Hc⟩ | exact ⟨trivial, Hc⟩ | exact Hc)

end proof

end EtcdGrove
end Perennial
