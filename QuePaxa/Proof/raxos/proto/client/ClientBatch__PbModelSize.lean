/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelSize.lean`: cached (only under the witness),
the size cache from the batch's invariant, returned less one if above 0; otherwise the sender's tag and
varint, each message's tag, length varint and size (its own `PbModelSize(cached)`, under its witness when
cached: `cbMsgsFresh`), the id's tag, length and bytes, the unknown fields' length: `cbSize`, part by part
(`cbSize_eq`); the cache stored into the invariant (`pbCacheSt_store_set`: the frozen batch is the flag's
carrier, `cbRoC_cells`, so the flag is then the size), and the messages' witnesses collected through the loop.
-/
module

public import Proof.AbstractBullets
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelSize
public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelSize
public import Net.Spec.models_lab.pbcodec.SizeVarint
public import Net.Proof.models_lab.pbcodec.WireDefs
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.sync.atomic.StoreInt32
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -7% of this module's CPU (2026-12-23; notes/STATUS.md, "Build performance (2026-12-23)").
set_option abstractBullets 20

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

theorem cbSenderW0 (c : CbC) (h : c.sender = W64 0) : sint.Z (W64 0) = (cbSenderSize c.sender : Int) := by
  unfold cbSenderSize
  rw [h]
  rfl

theorem cbSenderW1 (c : CbC) (h : ¬ c.sender = W64 0) :
    sint.Z (W64 0 + W64 1 + W64 (varintSize (uint.nat c.sender) : Int)) = (cbSenderSize c.sender : Int) := by
  have h1 : ¬ uint.nat c.sender = 0 := fun e => h ((cb_uint_nat_eq_zero _).1 e)
  unfold cbSenderSize
  rw [if_neg h1]
  have hv := varintSize_le10 (uint.nat c.sender) (by
    have := c.sender.isLt; simpa [uint.nat] using this)
  generalize varintSize (uint.nat c.sender) = V at hv ⊢
  simp only [W64, ← BitVec.ofInt_add]
  rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
  push_cast
  omega

/-- The size the id and the unknown fields add to the running sum `A`, as the code sums it. -/
theorem cbSizeW_id_ne (nv lu : w64) (A : Nat) (id uf : List w8) (hn : sint.Z nv = A)
    (hul : uf.length = sint.nat lu ∧ 0 ≤ sint.Z lu) (hsl : id.length < 2 ^ 63) (hne : id ≠ [])
    (hsz : A + cbStrSize id + uf.length < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 (id.length : Int))) : Int) +
      W64 (id.length : Int) + lu) = A + cbStrSize id + uf.length := by
  have hv : uint.nat (W64 (id.length : Int)) = id.length := by word
  rw [hv]
  have hvs := varintSize_le10 id.length (by omega)
  unfold cbStrSize at hsz ⊢
  rw [if_neg hne] at hsz ⊢
  rw [models_lab.pbcodec.w64OfNat lu uf.length (models_lab.pbcodec.uintOfSint _ _ hul)]
  have hnv : nv = W64 (A : Int) := by
    apply BitVec.eq_of_toInt_eq; rw [← hn]; simp only [W64]; rw [BitVec.toInt_ofInt]
    have : sint.Z nv = nv.toInt := rfl
    rw [← this, hn]; symm; apply Int.bmod_eq_of_le <;> omega
  rw [hnv]
  generalize varintSize id.length = V at hvs hsz ⊢
  simp only [W64, ← BitVec.ofInt_add]
  rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
  push_cast
  omega

theorem cbSizeW_id_nil (nv lu : w64) (A : Nat) (id uf : List w8) (hn : sint.Z nv = A)
    (hul : uf.length = sint.nat lu ∧ 0 ≤ sint.Z lu) (he : id = [])
    (hsz : A + cbStrSize id + uf.length < 2 ^ 63) :
    sint.Z (nv + lu) = A + cbStrSize id + uf.length := by
  unfold cbStrSize at hsz ⊢
  rw [if_pos he] at hsz ⊢
  rw [models_lab.pbcodec.w64OfNat lu uf.length (models_lab.pbcodec.uintOfSint _ _ hul)]
  have hnv : nv = W64 (A : Int) := by
    apply BitVec.eq_of_toInt_eq; simp only [W64]; rw [BitVec.toInt_ofInt]
    have : sint.Z nv = nv.toInt := rfl
    rw [← this, hn]; symm; apply Int.bmod_eq_of_le <;> omega
  rw [hnv]
  simp only [W64, ← BitVec.ofInt_add]
  rw [← W64, models_lab.pbcodec.sintW64 _ (by omega) (by omega)]
  push_cast
  omega

set_option goose.wp.extras true

set_option maxHeartbeats 8000000 in
theorem raxos.proto.client.ClientBatch.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SizeS : raxos.proto.client.ClientBatch_SingleMessage.PbModelSize.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hm := Hro
  iunfold cbRoC at Hm
  icases Hm with ⟨%ms, %ps, %Hl, #HS, #HM, #HMs, #Hss, #HI, #Hpb, %Hlv, -⟩
  ihave ⟨Hfr0, Hfrs⟩ := cbFresh_split l c ms ps fr $$ HM HMs Hfr
  iunfold cbHidden at Hpb
  ihave ⟨%γ, #Hinv, Hset⟩ := (pbFresh_opt raxos.proto.client.ClientBatch l c.uf (cbSize c) fr) $$ Hpb Hfr0
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #HUs⟩, %Huf⟩
  iunfold pbCacheInv at Hinv
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hss
  ihave %Hsl := ownSlice_len _ _ _ $$ HMs
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached: the size cache, from the invariant (the size, for a caller holding the witness)
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := (pbCacheSt_opt raxos.proto.client.ClientBatch l c.uf γ sc o (cbSize c) fr) $$ Ho Hset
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
  -- the size, part by part (both the uncached call and a cached one whose cache is 0)
  all_goals (try wp_auto)
  all_goals ihave %Hul := ownSlice_len _ _ _ $$ HUs
  all_goals ihave #Hfrs := Hfrs
  -- `Sender`
  all_goals wp_if_destruct
  all_goals (try wp_apply wp_SizeVarint)
  all_goals (try wp_auto)
  all_goals
    first
      | have Hn0 := cbSenderW0 c (by assumption)
      | have Hn0 := cbSenderW1 c (by assumption)
  -- the messages
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "%Hj" ∷ ⌜j ≤ c.msgs.length⌝ ∗
        "HEW" ∷ (⌜cbSize c < 2 ^ 63⌝ -∗ [∗list] s;p ∈ c.msgs.take j;ps.take j, cbSingleFresh p s) ∗
        "%Hn" ∷ ⌜cbSize c < 2 ^ 63 →
          sint.Z nv = ((cbSenderSize c.sender + cbMsgsSize (c.msgs.take j) : Nat) : Int)⌝ : IProp GF)
        $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · ipureintro; omega
      isplitr
      · iintro _
        simp only [List.take_zero]
        iapply (BigSepL2.bigSepL2_nil (Φ := fun _ s p => cbSingleFresh (GF := GF) p s)).2
        iempintro
      ipureintro
      intro _
      simp only [List.take_zero, cbMsgsSize, List.map_nil, List.sum_nil, Nat.add_zero]
      exact Hn0
    wp_for HI
    by_cases hj : j < c.msgs.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ms.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨x, hx⟩ : ∃ x, ps[j]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨s, hs⟩ : ∃ s, c.msgs[j]? = some s := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ s p => cbSingleRoC (GF := GF) p s) hs hx $$ Hss
      wp_apply (wp_load_slice_index (V := Loc) ms (sint.Z (W64 (j : Int))) ps DFrac.discard x h0) $$ [] as -
      · iframe HMs; ipureintro; rw [hsj]; exact hx
      try wp_auto
      ihave #Hxf := cbFresh_lookup ps c.msgs j x s hx hs fr $$ Hfrs
      wp_apply (wp_SizeS x s _ fr hcf) $$ [$Hx $Hxf] as %k ⟨%Hk, Hkw⟩
      ihave Hkw : (⌜cbSingleSize s < 2 ^ 63⌝ -∗ cbSingleFresh (GF := GF) x s) $$ [Hkw]
      · first
          | iexact Hkw
          | (iclear Hkw
             have hfr : fr = true := hcf rfl
             subst hfr
             iintro _
             simp only [↓reduceIte]
             iexact Hxf)
      have hsle := cbSingleSize_le_cbSize c s (List.mem_of_getElem? hs)
      ihave HEW := cbFresh_snoc (cbSize c < 2 ^ 63) ps c.msgs j x s hx hs (fun h => by omega) $$ HEW Hkw
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, x
      rw [hw]
      iframe
      ipureintro
      refine ⟨hj, ?_⟩
      intro hsz
      have hb := cbSize_loop_bound c j s hs
      rw [cbMsgsSize_take_succ c.msgs j s hs]
      have := sizeStep nv k _ (cbSingleSize s) (Hn hsz) (Hk (by omega)) (by omega)
      push_cast at this ⊢
      omega
    · have hc := rangeIdx_end j ms.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hje : j = c.msgs.length := by omega
      subst hje
      rw [List.take_length, List.take_of_length_le (show ps.length ≤ c.msgs.length by omega)] at *
      try wp_auto
      -- `Id`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
      wp_if_destruct
      all_goals first
        | (have hid : c.id ≠ [] := by
             have : c.id.length ≠ 0 := by word
             intro h; rw [h] at this; exact this rfl
           wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl2
           wp_apply wp_SizeVarint
           wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl3
           (try wp_auto))
        | (have hid : c.id = [] := by
             have : c.id.length = 0 := by word
             exact List.eq_nil_of_length_eq_zero this
           (try wp_auto))
      -- the cache stored (the frozen batch is the flag's carrier, so the flag is then the size), the size
      -- returned, the witness assembled
      all_goals wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : cbSize c < 2 ^ 63 → sint.Z M = cbSize c := by
          intro hsz
          subst hM
          have hsz' := hsz
          rw [cbSize_eq] at hsz' ⊢
          first
            | (have := cbSizeW_id_ne nv us.len _ c.id c.uf (Hn hsz) Hul Hsl0 hid (by omega)
               push_cast at this ⊢; omega)
            | (have := cbSizeW_id_nil nv us.len _ c.id c.uf (Hn hsz) Hul hid (by omega)
               push_cast at this ⊢; omega)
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
        ihave #Hc := cbRoC_cells l c $$ Hro
        imod pbCacheSt_store_set raxos.proto.client.ClientBatch l c.uf γ sc' o' (cbSize c) _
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
          unfold cbFresh cbMsgsFresh pbFresh pbCacheInv
          isplitl [Hrf]
          · iexists γ
            iframe Hinv
            iapply Hrf
            ipureintro; exact Hc.2
          iexists ms, ps
          iframe HM HMs
          iapply HEW
          ipureintro; exact Hc.2


end proof

end Perennial
