/-
The proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/Member__PbModelSize.lean`: cached, the size cache is loaded (from
`pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise the fields'
parts in order, each joined (`wp_join`) into the running sum claimed under the size bound: `ID` (a `uint64`: tag and
varint if non-zero, as `MemberUpdateRequest`'s), `Name` (tag, length and bytes if non-empty, as
`AuthRoleAddRequest`'s), a range loop over `PeerURLs` and one over `ClientURLs` (as `MemberUpdateRequest`'s over
`PeerURLs`, `PbEncLoop.lean`'s `sizeStep`: each element's tag, length and bytes, the running sum `bytesRepSize` of
the elements so far), `IsLearner` (its tag and the one-byte varint of `EncodeBool`'s `1` if true, as
`AuthStatusResponse`'s `Enabled`); then the unknown fields' length: `memberSize`; the cache stored into the level's
invariant (frozen) or struct (owned).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.Member__PbModelSize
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

/-- A set `uint64`'s part (its tag and varint). -/
theorem member_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem member_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem member_size_eq (c : MemberC) :
    memberSize c = varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs + bytesRepSize c.clientURLs +
      (if c.isLearner then 2 else 0) + c.uf.length := rfl

theorem member_idxX (c : MemberC) (nv x : w64) (hxc : c.id = x) (hx : ¬ x = 0)
    (hn : memberSize c < 2 ^ 63 → sint.Z nv = 0) :
    memberSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (varSize c.id : Nat) := by
  intro hb; subst hxc; have hs := member_size_eq c
  have := member_varStep nv c.id 0 hx (by rw [hn hb]; rfl) (by omega)
  simpa using this

theorem member_idx0 (c : MemberC) (nv x : w64) (hxc : c.id = x) (hx : x = 0)
    (hn : memberSize c < 2 ^ 63 → sint.Z nv = 0) :
    memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat) := by
  intro hb; subst hxc; have := member_var0 nv c.id 0 hx (by rw [hn hb]; rfl); simpa using this

/-- A non-empty string's part (its tag, length and bytes). -/
theorem member_strStep (nv : w64) (e : List w8) (A : Nat) (he : ¬ e = []) (hl : e.length < 2 ^ 63)
    (hn : sint.Z nv = A) (hb : A + EtcdPb.lenSize e < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (A + EtcdPb.lenSize e : Nat) := by
  have hls : EtcdPb.lenSize e = 1 + varintSize e.length + e.length := by unfold EtcdPb.lenSize; rw [if_neg he]
  rw [hls] at hb ⊢
  have hk : sint.Z (W64 e.length) = e.length := by word
  rw [sizeStep nv (W64 e.length) A e.length hn hk (by omega)]
  push_cast; omega

theorem member_nameX (c : MemberC) (nv : w64) (e : List w8) (hec : c.name = e) (he : ¬ e = [])
    (hl : e.length < 2 ^ 63) (hn : memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat)) :
    memberSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 e.length)) : Int) + W64 e.length) =
      (varSize c.id + EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec
  have hs := member_size_eq c
  exact member_strStep nv c.name _ he hl (hn hb) (by omega)

theorem member_name0 (c : MemberC) (nv : w64) (e : List w8) (hec : c.name = e) (he : e = [])
    (hn : memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id : Nat)) :
    memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name : Nat) := by
  intro hb; subst hec; rw [hn hb]; simp [EtcdPb.lenSize, he]

/-- One `PeerURLs` element's part added to the running sum. -/
theorem member_loopStep3 (c : MemberC) (j : Nat) (k : List w8) (hk : c.peerURLs[j]? = some k) (nv : w64)
    (hn : memberSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize (c.peerURLs.take j) : Nat)) :
    memberSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize (c.peerURLs.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberStrRepSize_take_le c.peerURLs (j + 1)
  rw [bytesRepSize_take_succ c.peerURLs j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := member_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

/-- One `ClientURLs` element's part added to the running sum. -/
theorem member_loopStep4 (c : MemberC) (j : Nat) (k : List w8) (hk : c.clientURLs[j]? = some k) (nv : w64)
    (hn : memberSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs +
        bytesRepSize (c.clientURLs.take j) : Nat)) :
    memberSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs +
          bytesRepSize (c.clientURLs.take (j + 1)) : Nat) := by
  intro hb
  have hle := memberStrRepSize_take_le c.clientURLs (j + 1)
  rw [bytesRepSize_take_succ c.clientURLs j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := member_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

theorem member_stepB (nv e : w64) (A : Nat) (he : uint.nat e = 1) (hn : sint.Z nv = A) (hb : A + 2 < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat e) : Int)) = A + 2 := by
  rw [he]
  have : varintSize 1 = 1 := by simp [varintSize, Wire.varintEnc_lt128]
  rw [this]; word

/-- `IsLearner`'s part: set (its tag and the one-byte varint of `1`). -/
theorem member_lrnX (c : MemberC) (nv : w64) (hm : c.isLearner = true)
    (hn : memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs +
      bytesRepSize c.clientURLs : Nat)) :
    memberSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize 1 : Int)) =
      (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs + bytesRepSize c.clientURLs +
        (if c.isLearner then 2 else 0) : Nat) := by
  intro hb
  have hs := member_size_eq c
  simp only [hm, ↓reduceIte] at hs ⊢
  have h := member_stepB nv (W64 1) _ rfl (hn hb) (by omega)
  rw [show uint.nat (W64 1) = 1 from rfl] at h
  rw [h]; push_cast; omega

/-- `IsLearner`'s part: unset. -/
theorem member_lrn0 (c : MemberC) (nv : w64) (hm : c.isLearner = false)
    (hn : memberSize c < 2 ^ 63 → sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs +
      bytesRepSize c.clientURLs : Nat)) :
    memberSize c < 2 ^ 63 → sint.Z nv =
      (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs + bytesRepSize c.clientURLs +
        (if c.isLearner then 2 else 0) : Nat) := by
  intro hb; rw [hn hb, hm]; simp

/-- The size after the fields and the unknown fields. -/
theorem member_end (c : MemberC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : memberSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.id + EtcdPb.lenSize c.name + bytesRepSize c.peerURLs + bytesRepSize c.clientURLs +
        (if c.isLearner then 2 else 0) : Nat)) :
    memberSize c < 2 ^ 63 → sint.Z (nv + L) = memberSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := member_size_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem Member.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Member.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := memberRoC_cells l c $$ Hro
  iunfold memberRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold memberCells at Hc
  icases Hc with ⟨%s1, %s2, #Hf, #HB1, #HB2⟩
  iunfold memberFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4, #HF5⟩
  iunfold memberFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt etcdserverpb.Member l c.uf (memberSize c) fr $$ Hpb Hfr
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HB2
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt etcdserverpb.Member l c.uf γ sc o (memberSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨x, e, kl, kl2, bl, u⟩
  all_goals simp only at Huf Hul Hsl Hsl2 ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.id : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv2 = (varSize rc.id + EtcdPb.lenSize rc.name : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      exact member_loopStep3 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.peerURLs = kl := by subst hrc; rfl
    have Hn3 : memberSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `ClientURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl2.length⌝ ∗
        "%Hn" ∷ ⌜memberSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize (rc.clientURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn3 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl2.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s2.len Hsl2.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl2[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) s2 (sint.Z (W64 (j : Int))) kl2 DFrac.discard en h0) as HS'
      · isplitr
        · iexact HB2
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
      exact member_loopStep4 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j s2.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl2.length := by omega
    subst hjl
    have hrk : rc.clientURLs = kl2 := by subst hrc; rfl
    have Hn4 : memberSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize rc.clientURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv5" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv5 = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize rc.clientURLs + (if rc.isLearner then 2 else 0) : Nat)⌝)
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
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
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
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
  all_goals
    have key0 := member_end rc nv5 us.len hul' Hnv5
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : memberSize rc < 2 ^ 63 → sint.Z M = memberSize rc := by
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
      imod pbCacheSt_store_set etcdserverpb.Member l _ γ sc' o' _ _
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
        unfold memberFresh pbFresh pbCacheInv
        iexists γ
        iframe Hinv
        iapply Hrf
        ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem Member.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_EncodeBool : models_lab.pbcodec.EncodeBool.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    Member.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold memberOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold memberOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%d2, HB2⟩, ⟨%du, HUs⟩, %Hvals⟩
  obtain ⟨hX1, hX2, hX5, Huf⟩ := Hvals
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  ihave %Hsl2 := ownSlice_len _ _ _ $$ HB2
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, e, kl, kl2, bl, u⟩
  rcases sv with ⟨st, X1, NM, IDS, CDS, X5, us, S⟩
  simp only at Huf Hsc Hul Hsl Hsl2 hcached hrc hX1 hX2 hX5 ⊢
  subst S X1 NM X5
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
    · unfold memberOwnAt memberOwnV
      iexists (etcdserverpb.Member.mk st _ _ _ _ _ us _)
      isplitl [state ID Name PeerURLs ClientURLs IsLearner unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HB2]
        · iexists d2; iexact HB2
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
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
        "%Hn0" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `ID`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "ID" ∷ l.[etcdserverpb.Member, go!"ID"] ↦ x ∗
        "%Hnv1" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.id : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact member_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact member_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Name`
  all_goals
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Name" ∷ l.[etcdserverpb.Member, go!"Name"] ↦ e ∗
        "%Hnv2" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv2 = (varSize rc.id + EtcdPb.lenSize rc.name : Nat)⌝)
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
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
    · first
        | (repeat' (first | wp_apply wp_SizeVarint | wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_); try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : e.length ≠ 0 := (by word); exact member_nameX rc nv1 _ (by subst hrc; rfl) (by intro h; exact _g (by simp [h])) Hsl0 Hnv1)
             | exact member_name0 rc nv1 _ (by subst hrc; rfl) (by apply List.eq_nil_of_length_eq_zero; word) Hnv1)
  -- `PeerURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜memberSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize (rc.peerURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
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
      exact member_loopStep3 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j IDS.len Hsl.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk : rc.peerURLs = kl := by subst hrc; rfl
    have Hn3 : memberSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `ClientURLs`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HB2" ∷ CDS ↦*{d2} kl2 ∗
        "%Hj" ∷ ⌜j ≤ kl2.length⌝ ∗
        "%Hn" ∷ ⌜memberSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize (rc.clientURLs.take j) : Nat)⌝ : IProp GF) $$ [i n e HB2]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hn3 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl2.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j CDS.len Hsl2.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨en, hen⟩ : ∃ en, kl2[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      wp_apply (wp_load_slice_index (V := GoString) CDS (sint.Z (W64 (j : Int))) kl2 d2 en h0) $$ [HB2] as HB2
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
      exact member_loopStep4 rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j CDS.len Hsl2.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl2.length := by omega
    subst hjl
    have hrk : rc.clientURLs = kl2 := by subst hrc; rfl
    have Hn4 : memberSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize rc.clientURLs : Nat) := by
      intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
    clear Hn Hj hj hc hrk
    try wp_auto
  -- `IsLearner`
  all_goals
    wp_join iprop(∃ nv5 : w64, "n" ∷ n_ptr ↦ nv5 ∗ "m" ∷ m_ptr ↦ l ∗
        "IsLearner" ∷ l.[etcdserverpb.Member, go!"IsLearner"] ↦ bl ∗
        "%Hnv5" ∷ ⌜memberSize rc < 2 ^ 63 → sint.Z nv5 = (varSize rc.id + EtcdPb.lenSize rc.name + bytesRepSize rc.peerURLs + bytesRepSize rc.clientURLs + (if rc.isLearner then 2 else 0) : Nat)⌝)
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
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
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
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : rc.isLearner = true := (by subst hrc; first | rfl | assumption)
                exact member_lrnX rc nv _g Hn4)
             | (have _g : rc.isLearner = false := (by subst hrc; first | rfl | (apply Bool.eq_false_iff.mpr; assumption))
                exact member_lrn0 rc nv _g Hn4))
  all_goals
    have key0 := member_end rc nv5 us.len hul' Hnv5
    try wp_auto
    wp_if_destruct
    all_goals
      first
        | obtain ⟨M, hM⟩ := w64_name_lt Hif
        | obtain ⟨M, hM⟩ := w64_name_nlt Hif
      have key : memberSize rc < 2 ^ 63 → sint.Z M = memberSize rc := by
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
      · unfold memberOwnAt memberOwnV
        iexists (etcdserverpb.Member.mk st _ _ _ _ _ us _)
        isplitl [state ID Name PeerURLs ClientURLs IsLearner unknownFields sizeCache]
        · iapply typedPointsto_combine _ _ _ Hl0
          simp only [TypedPointsto.typedPointstoDef]
          iframe
        isplitl
        · isplitl [HB1]
          · iexists d1; iexact HB1
          isplitl [HB2]
          · iexists d2; iexact HB2
          isplitl [HUs]
          · iexists du; iexact HUs
          ipureintro; exact ⟨rfl, rfl, rfl, Huf⟩
        ipureintro; rfl
      ipureintro
      intro hsz
      exact ⟨key hsz, cacheStore_of_sum M _ _
        (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
