/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/MemberUpdateRequest__PbModelSize.lean`: cached, the size cache is loaded (from
`pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each non-zero `int64`'s
part (`ID`, a `uint64`, before the loop; tag and varint, joined with `wp_join` as
`LeaseTimeToLiveResponse`'s `ID`) and a range
loop over `PeerURLs` (as `LeaseTimeToLiveResponse`'s over `Keys`, `PbEncLoop.lean`'s `sizeStep`): each element's tag,
length and bytes, its length `len(e)` of the string itself, the running sum `bytesRepSize` of the elements so far;
then the unknown fields' length: `memberUpdReqSize`; the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.MemberUpdateRequest__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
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

/-- A set `int64`'s part (its tag and varint). -/
theorem memberUpdReq_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem memberUpdReq_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem memberUpdReq_size_eq (c : MemberUpdReqC) :
    memberUpdReqSize c = varSize c.id + bytesRepSize c.peerURLs + c.uf.length := rfl

theorem memberUpdReq_idxX (c : MemberUpdReqC) (nv x : w64) (hxc : c.id = x) (hx : ¬ x = 0)
    (hn : memberUpdReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    memberUpdReqSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (varSize c.id : Nat) := by
  intro hb; subst hxc; have hs := memberUpdReq_size_eq c
  have := memberUpdReq_varStep nv c.id 0 hx (by rw [hn hb]; rfl) (by omega)
  simpa using this

theorem memberUpdReq_idx0 (c : MemberUpdReqC) (nv x : w64) (hxc : c.id = x) (hx : x = 0)
    (hn : memberUpdReqSize c < 2 ^ 63 → sint.Z nv = 0) :
    memberUpdReqSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat) := by
  intro hb; subst hxc; have := memberUpdReq_var0 nv c.id 0 hx (by rw [hn hb]; rfl); simpa using this

/-- One element's part added to the running sum. -/
theorem memberUpdReq_loopStep (c : MemberUpdReqC) (j : Nat) (k : List w8) (hk : c.peerURLs[j]? = some k) (nv : w64)
    (hn : memberUpdReqSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + bytesRepSize (c.peerURLs.take j) : Nat)) :
    memberUpdReqSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (varSize c.id + bytesRepSize (c.peerURLs.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberUpdReqRepSize_take_le c.peerURLs (j + 1)
  rw [bytesRepSize_take_succ c.peerURLs j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := memberUpdReq_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

/-- The size after the scalars, the elements and the unknown fields. -/
theorem memberUpdReq_end (c : MemberUpdReqC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : memberUpdReqSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + bytesRepSize c.peerURLs : Nat)) :
    memberUpdReqSize c < 2 ^ 63 → sint.Z (nv + L) = memberUpdReqSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := memberUpdReq_size_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem MemberUpdateRequest.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    MemberUpdateRequest.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := memberUpdReqRoC_cells l c $$ Hro
  iunfold memberUpdReqRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold memberUpdReqCells at Hc
  icases Hc with ⟨%s1, #Hf, #HB1⟩
  iunfold memberUpdReqFields at Hf
  icases Hf with ⟨#HF1, #HF2⟩
  iunfold memberUpdReqFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.MemberUpdateRequest l c.uf (memberUpdReqSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.MemberUpdateRequest l c.uf γ sc o (memberUpdReqSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨x, kl, u⟩
  all_goals simp only at Huf Hul Hsl ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.id : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv1 hb]; simp [bytesRepSize]⟩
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
      exact memberUpdReq_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.peerURLs = kl := by subst hrc; rfl
      have Hn' : memberUpdReqSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + bytesRepSize rc.peerURLs : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      try wp_auto
      have key0 := memberUpdReq_end rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : memberUpdReqSize rc < 2 ^ 63 → sint.Z M = memberUpdReqSize rc := by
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
        imod pbCacheSt_store_set etcdserverpb.MemberUpdateRequest l _ γ sc' o' _ _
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
          unfold memberUpdReqFresh pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem MemberUpdateRequest.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    MemberUpdateRequest.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold memberUpdReqOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold memberUpdReqOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%du, HUs⟩, %Hvals⟩
  obtain ⟨hX1, Huf⟩ := Hvals
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, kl, u⟩
  rcases sv with ⟨st, X1, IDS, us, S⟩
  simp only at Huf Hsc Hul Hsl hcached hrc hX1 ⊢
  subst S X1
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
    · unfold memberUpdReqOwnAt memberUpdReqOwnV
      iexists (etcdserverpb.MemberUpdateRequest.mk st _ _ us _)
      isplitl [state ID PeerURLs unknownFields sizeCache]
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
        "%Hn0" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "ID" ∷ l.[etcdserverpb.MemberUpdateRequest, go!"ID"] ↦ x ∗
        "%Hnv1" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.id : Nat)⌝)
      with [n m ID] as ⟨%nv1, n, m, ID, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact memberUpdReq_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact memberUpdReq_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberUpdReqSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv1 hb]; simp [bytesRepSize]⟩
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
      exact memberUpdReq_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j IDS.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.peerURLs = kl := by subst hrc; rfl
      have Hn' : memberUpdReqSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + bytesRepSize rc.peerURLs : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      try wp_auto
      have key0 := memberUpdReq_end rc nv us.len hul' Hn'
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : memberUpdReqSize rc < 2 ^ 63 → sint.Z M = memberUpdReqSize rc := by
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
        · unfold memberUpdReqOwnAt memberUpdReqOwnV
          iexists (etcdserverpb.MemberUpdateRequest.mk st _ _ us _)
          isplitl [state ID PeerURLs unknownFields sizeCache]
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
