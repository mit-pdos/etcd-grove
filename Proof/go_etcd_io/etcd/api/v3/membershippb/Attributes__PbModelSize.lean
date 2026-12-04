/-
The proof of `Spec/go_etcd_io/etcd/api/v3/membershippb/Attributes__PbModelSize.lean`: cached, the size cache is
loaded (from `pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise
`Name` (tag, length and bytes if non-empty) joined (`wp_join`), then a range loop over `ClientUrls` (each element's
tag, length and bytes), then the unknown fields' length: `attrsSize`; the cache is stored. (`etcdserverpb.Member`'s
proof without the `ID` join, the `ClientURLs` loop and the `IsLearner` join.)
-/
module

public import Spec.go_etcd_io.etcd.api.v3.membershippb.Attributes__PbModelSize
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
variable [package_sem : go_etcd_io.etcd.api.v3.membershippb.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- A set `uint64`'s part (its tag and varint). -/
theorem attrs_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem attrs_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem attrs_size_eq (c : AttrsC) :
    attrsSize c = EtcdPb.lenSize c.name + bytesRepSize c.clientUrls + c.uf.length := rfl

/-- A non-empty string's part (its tag, length and bytes). -/
theorem attrs_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem attrs_nameX (c : AttrsC) (nv : w64) (e : List w8) (hec : c.name = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : attrsSize c < 2 ^ 63 → sint.Z nv = 0) :
    attrsSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec
  have hs := attrs_size_eq c
  have := attrs_strStep nv c.name 0 he hl (hn hb) (by omega)
  rw [Nat.zero_add] at this; exact this

theorem attrs_name0 (c : AttrsC) (nv : w64) (e : List w8) (hec : c.name = e) (he : e = [])
    (hn : attrsSize c < 2 ^ 63 → sint.Z nv = 0) :
    attrsSize c < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- One `ClientUrls` element's part added to the running sum. -/
theorem attrs_loopStep3 (c : AttrsC) (j : Nat) (k : List w8) (hk : c.clientUrls[j]? = some k) (nv : w64)
    (hn : attrsSize c < 2 ^ 63 →
      sint.Z nv = (EtcdPb.lenSize c.name + bytesRepSize (c.clientUrls.take j) : Nat)) :
    attrsSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (EtcdPb.lenSize c.name + bytesRepSize (c.clientUrls.take (j + 1)) : Nat) := by
  intro hb
  have hle := attrsStrRepSize_take_le c.clientUrls (j + 1)
  rw [bytesRepSize_take_succ c.clientUrls j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := attrs_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

/-- The size after the fields and the unknown fields. -/
theorem attrs_end (c : AttrsC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : attrsSize c < 2 ^ 63 →
      sint.Z nv = (EtcdPb.lenSize c.name + bytesRepSize c.clientUrls : Nat)) :
    attrsSize c < 2 ^ 63 → sint.Z (nv + L) = attrsSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := attrs_size_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Attributes.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Attributes.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := attrsRoC_cells l c $$ Hro
  iunfold attrsRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold attrsCells at Hc
  icases Hc with ⟨%s1, #Hf, #HB1⟩
  iunfold attrsFields at Hf
  icases Hf with ⟨#HF2, #HF3⟩
  iunfold attrsFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt membershippb.Attributes l c.uf (attrsSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt membershippb.Attributes l c.uf γ sc o (attrsSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨e, kl, u⟩
  all_goals simp only at Huf Hul Hsl ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜attrsSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜attrsSize rc < 2 ^ 63 → sint.Z nv2 = (EtcdPb.lenSize rc.name : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `ClientUrls`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜attrsSize rc < 2 ^ 63 →
          sint.Z nv = (EtcdPb.lenSize rc.name + bytesRepSize (rc.clientUrls.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv2 hb]; simp [bytesRepSize]⟩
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
      exact attrs_loopStep3 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.clientUrls = kl := by subst hrc; rfl
    have Hn3 : attrsSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize rc.name + bytesRepSize rc.clientUrls : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  all_goals
    have key0 := attrs_end rc nv us.len hul' Hn3
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : attrsSize rc < 2 ^ 63 → sint.Z M = attrsSize rc := by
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
      imod pbCacheSt_store_set membershippb.Attributes l _ γ sc' o' _ _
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
        unfold attrsFresh pbFresh pbCacheInv
        iexists γ
        iframe Hinv
        iapply Hrf
        ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem Attributes.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Attributes.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold attrsOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold attrsOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%du, HUs⟩, %Hvals⟩
  obtain ⟨hX2, Huf⟩ := Hvals
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨e, kl, u⟩
  rcases sv with ⟨st, NM, IDS, us, S⟩
  simp only at Huf Hsc Hul Hsl hcached hrc hX2 ⊢
  subst S NM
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
    · unfold attrsOwnAt attrsOwnV
      iexists (membershippb.Attributes.mk st _ _ us _)
      isplitl [state Name ClientUrls unknownFields sizeCache]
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
        "%Hn0" ∷ ⌜attrsSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Name" ∷ l.[membershippb.Attributes, go!"Name"] ↦ e ∗
        "%Hnv2" ∷ ⌜attrsSize rc < 2 ^ 63 → sint.Z nv2 = (EtcdPb.lenSize rc.name : Nat)⌝)
      with [n m Name] as ⟨%nv2, n, m, Name, %Hnv2⟩
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact attrs_nameX rc nv0 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hn0)
             | exact attrs_name0 rc nv0 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hn0)
  -- `ClientUrls`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜attrsSize rc < 2 ^ 63 →
          sint.Z nv = (EtcdPb.lenSize rc.name + bytesRepSize (rc.clientUrls.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv2 hb]; simp [bytesRepSize]⟩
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
      exact attrs_loopStep3 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j IDS.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.clientUrls = kl := by subst hrc; rfl
    have Hn3 : attrsSize rc < 2 ^ 63 → sint.Z nv = (EtcdPb.lenSize rc.name + bytesRepSize rc.clientUrls : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  all_goals
    have key0 := attrs_end rc nv us.len hul' Hn3
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : attrsSize rc < 2 ^ 63 → sint.Z M = attrsSize rc := by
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
      · unfold attrsOwnAt attrsOwnV
        iexists (membershippb.Attributes.mk st _ _ us _)
        isplitl [state Name ClientUrls unknownFields sizeCache]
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
