/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch_SingleMessage__PbModelSize.lean`: cached, the size
cache is loaded from the message's `protobuf` invariant (`pbMsg`; the caller's witness's, whose flag says the
cache is `cacheStore` of the size) and, if above 0, returned less one; otherwise the string adds its tag, its
length's varint and its bytes, then the unknown fields' length (frozen beside the invariant): `cbSingleSize`;
the cache is stored into the invariant (`pbCacheSt_store_set`: the frozen fields are the flag's carrier, so the
flag is then the size). As `ConfChangeSingle`'s.
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]
variable [models_lab.pbcodec.Assumptions]

theorem varintSize_le10 (n : Nat) (h : n < 2 ^ 64) : varintSize n ≤ 10 :=
  varintSize_le_of_lt128 9 n (by
    have : (2 : Nat) ^ 64 ≤ 128 ^ 10 := by decide
    omega)

/-- The size a non-empty string and the unknown fields add up to, as the code sums it. -/
theorem cbSingleSizeW_ne (s : CbSingleC) (lu : w64) (hul : s.uf.length = sint.nat lu ∧ 0 ≤ sint.Z lu)
    (hsl : s.str.length < 2 ^ 63) (hne : s.str ≠ []) (hsz : cbSingleSize s < 2 ^ 63) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat (W64 (s.str.length : Int))) : Int) +
      W64 (s.str.length : Int) + lu) = cbSingleSize s := by
  have hv : uint.nat (W64 (s.str.length : Int)) = s.str.length := by word
  rw [hv]
  have hvs := varintSize_le10 s.str.length (by omega)
  unfold cbSingleSize cbStrSize at hsz ⊢
  rw [if_neg hne] at hsz ⊢
  rw [models_lab.pbcodec.w64OfNat lu s.uf.length (models_lab.pbcodec.uintOfSint _ _ hul)]
  generalize varintSize s.str.length = V at hvs hsz ⊢
  simp only [W64, ← BitVec.ofInt_add]
  rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
  push_cast
  omega

/-- The size of an empty string and the unknown fields, as the code sums it. -/
theorem cbSingleSizeW_nil (s : CbSingleC) (lu : w64) (hul : s.uf.length = sint.nat lu ∧ 0 ≤ sint.Z lu)
    (he : s.str = []) (hsz : cbSingleSize s < 2 ^ 63) :
    sint.Z (W64 0 + lu) = cbSingleSize s := by
  unfold cbSingleSize cbStrSize at hsz ⊢
  rw [if_pos he] at hsz ⊢
  rw [models_lab.pbcodec.w64OfNat lu s.uf.length (models_lab.pbcodec.uintOfSint _ _ hul)]
  simp only [W64, ← BitVec.ofInt_add]
  rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
  omega

open Iris.ProofMode in
/-- A frozen message's fields are its carrier. -/
theorem cbSingle_cells_of (p : Loc) (s : CbSingleC) (us : GoSlice) (hp : p ≠ null) :
    (p.[raxos.proto.client.ClientBatch_SingleMessage, go!"Message"] ↦□ s.str : IProp GF) -∗
      p.[raxos.proto.client.ClientBatch_SingleMessage, go!"unknownFields"] ↦□ us -∗ us ↦*□ s.uf -∗
      pbCells raxos.proto.client.ClientBatch_SingleMessage p s.uf (cbSingleSize s) := by
  iintro #HM #HU #HUs
  rw [pbCells_cbSingle]
  iexists s
  unfold cbSingleFz
  isplitl
  · isplitr
    · ipureintro; exact hp
    iframe HM
    iexists us
    iframe HU HUs
  ipureintro; exact ⟨rfl, rfl⟩

set_option goose.wp.extras true

set_option maxHeartbeats 1000000 in
theorem raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro p s cached fr hcf
  wp_start as ⟨Hm, Hfr⟩
  iunfold cbSingleRoC at Hm
  icases Hm with ⟨%Hl, #HM, #Hpb⟩
  iunfold cbSingleFresh at Hfr
  iunfold cbSingleHidden at Hpb
  ihave ⟨%γ, #Hinv, Hset⟩ := (pbFresh_opt raxos.proto.client.ClientBatch_SingleMessage p s.uf (cbSingleSize s) fr) $$ Hpb Hfr
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := (pbCacheSt_opt raxos.proto.client.ClientBatch_SingleMessage p s.uf γ sc o (cbSingleSize s) fr) $$ Ho Hset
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
  -- the size, field by field (both the uncached call and a cached one whose cache is 0)
  all_goals (try wp_auto)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  all_goals wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl
  all_goals wp_if_destruct
  all_goals first
    | (have hstr : s.str ≠ [] := by
         have : s.str.length ≠ 0 := by word
         intro h; rw [h] at this; exact this rfl
       wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
       wp_apply wp_SizeVarint
       wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl3
       (try wp_auto))
    | (have hstr : s.str = [] := by
         have : s.str.length = 0 := by word
         exact List.eq_nil_of_length_eq_zero this
       (try wp_auto))
  -- the cache stored (into the invariant, which keeps the flag's claim; the frozen fields are its carrier, so
  -- the flag is then the size), the size returned
  all_goals wp_if_destruct
  all_goals
    first
      | obtain ⟨M, hM⟩ := w64_name_lt Hif
      | obtain ⟨M, hM⟩ := w64_name_nlt Hif
    have key : cbSingleSize s < 2 ^ 63 → sint.Z M = cbSingleSize s := by
      intro hsz
      subst hM
      first
        | exact cbSingleSizeW_ne s us.len Hul Hsl hstr hsz
        | exact cbSingleSizeW_nil s us.len Hul hstr hsz
    rw [← hM] at Hif ⊢
    wp_apply (wp_StoreInt32 _ _)
    iinv Hinv with >Hi Hclose
    try (exact CoPset.subseteq_top)
    icases Hi with ⟨%st', %sc', %o', Hst, Hsc, Ho⟩
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑pbN from Std.LawfulSet.empty_subset)
    iintro Hclose2
    inext
    iexists sc'
    iframe Hsc
    iintro Hsc
    imod Hclose2 with -
    ihave #Hc := cbSingle_cells_of p s us Hl $$ HM HU HUs
    imod pbCacheSt_store_set raxos.proto.client.ClientBatch_SingleMessage p s.uf γ sc' o' (cbSingleSize s) _
        (fun hsz => cacheStore_of_sum M _ _ (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩)
          (key hsz)) $$ Ho Hc with ⟨%o'', Ho, Hrf⟩
    imod Hclose $$ [Hst Hsc Ho] with -
    · inext; iexists st', _, o''; iframe
    imodintro
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact key
    · iintro %Hc
      unfold cbSingleFresh pbFresh pbCacheInv
      iexists γ
      iframe Hinv
      iapply Hrf
      ipureintro; exact Hc.2

end proof

end Perennial
