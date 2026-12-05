/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberAddRequest__PbModelSize.lean`: cached, the size cache is loaded (from
`pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise the fields'
parts in order: a range loop over `PeerURLs` (as `Member`'s, `PbEncLoop.lean`'s `sizeStep`: each element's tag,
length and bytes, the running sum `bytesRepSize` of the elements so far), `IsLearner` joined (`wp_join`) into the
running sum claimed under the size bound (its tag and the one-byte varint of `EncodeBool`'s `1` if true, as
`Member`'s); then the unknown fields' length: `memberAddReqSize`; the cache stored into the level's invariant
(frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberAddRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Spec.models_lab.pbcodec.EncodeBool
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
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

theorem memberAddReq_size_eq (c : MemberAddReqC) :
    memberAddReqSize c = bytesRepSize c.peerURLs + (if c.isLearner then 2 else 0) + c.uf.length := rfl

/-- One `PeerURLs` element's part added to the running sum. -/
theorem memberAddReq_loopStep (c : MemberAddReqC) (j : Nat) (k : List w8) (hk : c.peerURLs[j]? = some k) (nv : w64)
    (hn : memberAddReqSize c < 2 ^ 63 → sint.Z nv = (bytesRepSize (c.peerURLs.take j) : Nat)) :
    memberAddReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (bytesRepSize (c.peerURLs.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberAddReqRepSize_take_le c.peerURLs (j + 1)
  rw [bytesRepSize_take_succ c.peerURLs j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := memberAddReq_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

theorem memberAddReq_stepB (nv e : w64) (A : Nat) (he : uint.nat e = 1) (hn : sint.Z nv = A) (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat e) : Int)) = A + 2 := by
  rw [he]
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

/-- `IsLearner`'s part: set (its tag and the one-byte varint of `1`). -/
theorem memberAddReq_lrnX (c : MemberAddReqC) (nv : w64) (hm : c.isLearner = true)
    (hn : memberAddReqSize c < 2 ^ 63 → sint.Z nv = (bytesRepSize c.peerURLs : Nat)) :
    memberAddReqSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) =
      (bytesRepSize c.peerURLs + (if c.isLearner then 2 else 0) : Nat) := by
  intro hb
  have hs := memberAddReq_size_eq c
  simp only [hm, ↓reduceIte] at hs ⊢
  have h := memberAddReq_stepB nv (W64 1) _ rfl (hn hb) (by omega)
  rw [show uint.nat (W64 1) = 1 from rfl] at h
  rw [h]; push_cast; omega

/-- `IsLearner`'s part: unset. -/
theorem memberAddReq_lrn0 (c : MemberAddReqC) (nv : w64) (hm : c.isLearner = false)
    (hn : memberAddReqSize c < 2 ^ 63 → sint.Z nv = (bytesRepSize c.peerURLs : Nat)) :
    memberAddReqSize c < 2 ^ 63 → sint.Z nv =
      (bytesRepSize c.peerURLs + (if c.isLearner then 2 else 0) : Nat) := by
  intro hb; rw [hn hb, hm]; simp

/-- The size after the fields and the unknown fields. -/
theorem memberAddReq_end (c : MemberAddReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : memberAddReqSize c < 2 ^ 63 →
      sint.Z nv = (bytesRepSize c.peerURLs + (if c.isLearner then 2 else 0) : Nat)) :
    memberAddReqSize c < 2 ^ 63 → sint.Z (nv + L) = memberAddReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := memberAddReq_size_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberAddRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    MemberAddRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := memberAddReqRoC_cells l c $$ Hro
  iunfold memberAddReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold memberAddReqCells at Hc
  icases Hc with ⟨%s1, #Hf, #HB1⟩
  iunfold memberAddReqFields at Hf
  icases Hf with ⟨#HF1, #HF2⟩
  iunfold memberAddReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.MemberAddRequest l c.uf (memberAddReqSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.MemberAddRequest l c.uf γ sc o (memberAddReqSize c) fr $$ Ho Hset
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
      intro h hsz
      have hfr : fr = true := by
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨hsc, -⟩ := Hfsc hfr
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
  -- the size: the scalars and the elements, then the unknown fields
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨kl, bl, u⟩
  all_goals simp only at Huf Hul Hsl ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜memberAddReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberAddReqSize rc < 2 ^ 63 →
          sint.Z nv = (bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn0 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s1 (sint.Z (W64 (j : Int))) kl DFrac.discard en h0) as HS'
      · isplitr
        · iexact HB1
        ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact memberAddReq_loopStep rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.peerURLs = kl := by subst hrc; rfl
    have Hn3 : memberAddReqSize rc < 2 ^ 63 → sint.Z nv = (bytesRepSize rc.peerURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜memberAddReqSize rc < 2 ^ 63 → sint.Z nv5 = (bytesRepSize rc.peerURLs + (if rc.isLearner then 2 else 0) : Nat)⌝)
      with [n m] as ⟨%nv5, n, m, %Hnv5⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
  all_goals
    have key0 := memberAddReq_end rc nv5 us.len hul' Hnv5
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : memberAddReqSize rc < 2 ^ 63 → sint.Z M = memberAddReqSize rc := by
        rw [hM]; exact key0
      subst hrc
      rw [← hM] at Hif ⊢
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
      imod pbCacheSt_store_set etcdserverpb.MemberAddRequest l _ γ sc' o' _ _
          (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
            (key hsz)) $$ Ho Hcells with ⟨%o'', Ho, Hrf⟩
      imod Hclose $$ [Hst Hsc Ho] with -
      · inext; iexists st', _, o''; iframe
      imodintro
      wp_auto
      iapply HΦ
      isplitr
      · ipureintro
        intro _ hsz
        exact key hsz
      · iintro %Hc
        unfold memberAddReqFresh pbFresh pbCacheInv
        iexists γ
        iframe Hinv
        iapply Hrf
        ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem MemberAddRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    MemberAddRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold memberAddReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold memberAddReqOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%du, HUs⟩, %Hvals⟩
  obtain ⟨hX5, Huf⟩ := Hvals
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨kl, bl, u⟩
  rcases sv with ⟨st, IDS, X5, us, S⟩
  simp only at Huf Hsc Hul Hsl hcached hrc hX5 ⊢
  subst S X5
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
  · have hsc := hcached rfl
    iapply HΦ
    iexists sc
    isplitl
    · unfold memberAddReqOwnAt memberAddReqOwnV
      iexists (etcdserverpb.MemberAddRequest.mk st _ _ us _)
      isplitl [state PeerURLs IsLearner unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, Huf⟩
      ipureintro; rfl
    ipureintro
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
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜memberAddReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberAddReqSize rc < 2 ^ 63 →
          sint.Z nv = (bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn0 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j IDS.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) IDS (sint.Z (W64 (j : Int))) kl d1 en h0) $$ [HB1] as HB1
      · iframe; ipureintro; rw [hsj]; exact hen
      try wp_auto
      repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_)
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, en
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      exact memberAddReq_loopStep rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j IDS.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.peerURLs = kl := by subst hrc; rfl
    have Hn3 : memberAddReqSize rc < 2 ^ 63 → sint.Z nv = (bytesRepSize rc.peerURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "IsLearner" ∷ l.[etcdserverpb.MemberAddRequest, go!"IsLearner"] ↦ bl ∗
        "%Hnv5" ∷ ⌜memberAddReqSize rc < 2 ^ 63 → sint.Z nv5 = (bytesRepSize rc.peerURLs + (if rc.isLearner then 2 else 0) : Nat)⌝)
      with [n m IsLearner] as ⟨%nv5, n, m, IsLearner, %Hnv5⟩
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
    · first
        | (wp_apply wp_EncodeBool; wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact memberAddReq_lrnX rc nv _g Hn3)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact memberAddReq_lrn0 rc nv _g Hn3))
  all_goals
    have key0 := memberAddReq_end rc nv5 us.len hul' Hnv5
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : memberAddReqSize rc < 2 ^ 63 → sint.Z M = memberAddReqSize rc := by
        rw [hM]; exact key0
      subst hrc
      rw [← hM] at Hif ⊢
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
      isplitl
      · unfold memberAddReqOwnAt memberAddReqOwnV
        iexists (etcdserverpb.MemberAddRequest.mk st _ _ us _)
        isplitl [state PeerURLs IsLearner unknownFields sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HB1]
          · iexists d1; iexact HB1
          isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, Huf⟩
        ipureintro; rfl
      ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
