/-
The proof of `QuePaxa/Spec/raxos/replica/src/Decisions_DecidedSlot__PbModelSize.lean`: cached, the size cache is loaded (from
`pbMsg`'s invariant, frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each non-zero `int64`'s
part (`Index`, before the loop; `Proposer`, after it; tag and varint, joined with `wp_join` as
`LeaseTimeToLiveResponse`'s `ID`) and a range
loop over `Ids` (as `LeaseTimeToLiveResponse`'s over `Keys`, `PbEncLoop.lean`'s `sizeStep`): each element's tag,
length and bytes, its length `len(e)` of the string itself, the running sum `bytesRepSize` of the elements so far;
then the unknown fields' length: `qpDecSlotSize`; the cache stored into the level's invariant (frozen) or struct
(owned).
-/
module

public import QuePaxa.Spec.raxos.replica.src.Decisions_DecidedSlot__PbModelSize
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

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

/-- A set `int64`'s part (its tag and varint). -/
theorem qpDecSlot_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem qpDecSlot_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem qpDecSlot_size_eq (c : QpDecSlotC) :
    qpDecSlotSize c = varSize c.index + bytesRepSize c.ids + varSize c.proposer + c.uf.length := rfl

theorem qpDecSlot_idxX (c : QpDecSlotC) (nv x : w64) (hxc : c.index = x) (hx : ¬ x = 0)
    (hn : qpDecSlotSize c < 2 ^ 63 → sint.Z nv = 0) :
    qpDecSlotSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (varSize c.index : Nat) := by
  intro hb; subst hxc; have hs := qpDecSlot_size_eq c
  have := qpDecSlot_varStep nv c.index 0 hx (by rw [hn hb]; rfl) (by omega)
  simpa using this

theorem qpDecSlot_idx0 (c : QpDecSlotC) (nv x : w64) (hxc : c.index = x) (hx : x = 0)
    (hn : qpDecSlotSize c < 2 ^ 63 → sint.Z nv = 0) :
    qpDecSlotSize c < 2 ^ 63 → sint.Z nv = (varSize c.index : Nat) := by
  intro hb; subst hxc; have := qpDecSlot_var0 nv c.index 0 hx (by rw [hn hb]; rfl); simpa using this

/-- One element's part added to the running sum. -/
theorem qpDecSlot_loopStep (c : QpDecSlotC) (j : Nat) (k : List w8) (hk : c.ids[j]? = some k) (nv : w64)
    (hn : qpDecSlotSize c < 2 ^ 63 → sint.Z nv = (varSize c.index + bytesRepSize (c.ids.take j) : Nat)) :
    qpDecSlotSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (varSize c.index + bytesRepSize (c.ids.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpStrRepSize_take_le c.ids (j + 1)
  rw [bytesRepSize_take_succ c.ids j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := qpDecSlot_size_eq c
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega

theorem qpDecSlot_propX (c : QpDecSlotC) (nv x : w64) (hxc : c.proposer = x) (hx : ¬ x = 0)
    (hn : qpDecSlotSize c < 2 ^ 63 → sint.Z nv = (varSize c.index + bytesRepSize c.ids : Nat)) :
    qpDecSlotSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (varSize c.index + bytesRepSize c.ids + varSize c.proposer : Nat) := by
  intro hb; subst hxc; have hs := qpDecSlot_size_eq c
  exact qpDecSlot_varStep nv c.proposer _ hx (hn hb) (by omega)

theorem qpDecSlot_prop0 (c : QpDecSlotC) (nv x : w64) (hxc : c.proposer = x) (hx : x = 0)
    (hn : qpDecSlotSize c < 2 ^ 63 → sint.Z nv = (varSize c.index + bytesRepSize c.ids : Nat)) :
    qpDecSlotSize c < 2 ^ 63 → sint.Z nv = (varSize c.index + bytesRepSize c.ids + varSize c.proposer : Nat) := by
  intro hb; subst hxc; exact qpDecSlot_var0 nv c.proposer _ hx (hn hb)

/-- The size after the scalars, the elements and the unknown fields. -/
theorem qpDecSlot_end (c : QpDecSlotC) (nv L : w64) (hL : uint.nat L = c.uf.length)
    (hn : qpDecSlotSize c < 2 ^ 63 →
      sint.Z nv = (varSize c.index + bytesRepSize c.ids + varSize c.proposer : Nat)) :
    qpDecSlotSize c < 2 ^ 63 → sint.Z (nv + L) = qpDecSlotSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  have hs := qpDecSlot_size_eq c
  rw [sizeAdd nv _ _ (hn hb) (by omega)]
  rw [hs]; push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxDecisions_DecidedSlot.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    QpxDecisions_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpDecSlotRoC_cells l c $$ Hro
  iunfold qpDecSlotRoC at Hro
  icases Hro with ⟨%Hl, #Hc, #Hpb, %Huf⟩
  iunfold qpDecSlotCells at Hc
  icases Hc with ⟨%s1, #Hf, #HB1⟩
  iunfold qpDecSlotFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3⟩
  iunfold qpDecSlotFresh at Hfr
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.Decisions_DecidedSlot l c.uf (qpDecSlotSize c) fr $$ Hpb Hfr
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.Decisions_DecidedSlot l c.uf γ sc o (qpDecSlotSize c) fr $$ Ho Hset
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
  all_goals rcases c with ⟨x, kl, z, u⟩
  all_goals simp only at Huf Hul Hsl ⊢
  all_goals
    have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
    have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Index`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.index : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.index + bytesRepSize (rc.ids.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      exact qpDecSlot_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j s1.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.ids = kl := by subst hrc; rfl
      have Hn' : qpDecSlotSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.index + bytesRepSize rc.ids : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      try wp_auto
      -- `Proposer`
      wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
          "%Hnv4" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv4 = (varSize rc.index + bytesRepSize rc.ids + varSize rc.proposer : Nat)⌝)
        with [n m] as ⟨%nv4, n, m, %Hnv4⟩
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')

      have key0 := qpDecSlot_end rc nv4 us.len hul' Hnv4
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : qpDecSlotSize rc < 2 ^ 63 → sint.Z M = qpDecSlotSize rc := by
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
        imod pbCacheSt_store_set raxos.replica.src.Decisions_DecidedSlot l _ γ sc' o' _ _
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
          unfold qpDecSlotFresh pbFresh pbCacheInv
          iexists γ
          iframe Hinv
          iapply Hrf
          ipureintro; exact Hc.2

set_option maxHeartbeats 400000000 in
theorem QpxDecisions_DecidedSlot.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG)) :
    QpxDecisions_DecidedSlot.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc cached hcached
  wp_start as Hown
  iunfold qpDecSlotOwnAt at Hown
  icases Hown with ⟨%sv, Hl, Hv, %Hsc⟩
  iunfold qpDecSlotOwnV at Hv
  icases Hv with ⟨⟨%d1, HB1⟩, ⟨%du, HUs⟩, %Hvals⟩
  obtain ⟨hX1, hX3, Huf⟩ := Hvals
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HB1
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  rcases c with ⟨x, kl, z, u⟩
  rcases sv with ⟨st, S, us, X1, IDS, X3⟩
  simp only at Huf Hsc Hul Hsl hcached hrc hX1 hX3 ⊢
  subst S X1 X3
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
    · unfold qpDecSlotOwnAt qpDecSlotOwnV
      iexists (raxos.replica.src.Decisions_DecidedSlot.mk st _ us _ _ _)
      isplitl [state Index Ids Proposer unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitl
      · isplitl [HB1]
        · iexists d1; iexact HB1
        isplitl [HUs]
        · iexists du; iexact HUs
        ipureintro; exact ⟨rfl, rfl, Huf⟩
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
        "%Hn0" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Index`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Index" ∷ l.[raxos.replica.src.Decisions_DecidedSlot, go!"Index"] ↦ x ∗
        "%Hnv1" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv1 = (varSize rc.index : Nat)⌝)
      with [n m Index] as ⟨%nv1, n, m, Index, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpDecSlot_idxX rc nv0 _ (by subst hrc; rfl) _g Hn0)
             | exact qpDecSlot_idx0 rc nv0 _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 →
          sint.Z nv = (varSize rc.index + bytesRepSize (rc.ids.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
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
      exact qpDecSlot_loopStep rc j en (by subst hrc; exact hen) nv Hn
    · have hc := rangeIdx_end j IDS.len Hsl.2 (by omega) (by omega)
      simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
      try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      have hjl : j = kl.length := by omega
      subst hjl
      have hrk : rc.ids = kl := by subst hrc; rfl
      have Hn' : qpDecSlotSize rc < 2 ^ 63 → sint.Z nv = (varSize rc.index + bytesRepSize rc.ids : Nat) := by
        intro hb; have := Hn hb; rw [hrk, List.take_length] at this; rw [hrk]; exact this
      try wp_auto
      -- `Proposer`
      wp_join iprop(∃ nv4 : w64, "n" ∷ n_ptr ↦ nv4 ∗ "m" ∷ m_ptr ↦ l ∗
          "Proposer" ∷ l.[raxos.replica.src.Decisions_DecidedSlot, go!"Proposer"] ↦ z ∗
          "%Hnv4" ∷ ⌜qpDecSlotSize rc < 2 ^ 63 → sint.Z nv4 = (varSize rc.index + bytesRepSize rc.ids + varSize rc.proposer : Nat)⌝)
        with [n m Proposer] as ⟨%nv4, n, m, Proposer, %Hnv4⟩
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
      · first
          | (wp_apply wp_SizeVarint; try wp_auto)
          | skip
        first | wp_join_done | skip
        first
          | (iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')
          | (isplitr
             · ipureintro; rfl
             iexists _
             iframe
             ipureintro
             first
               | (have _g : ¬ z = 0 := (by assumption); exact qpDecSlot_propX rc nv _ (by subst hrc; rfl) _g Hn')
               | exact qpDecSlot_prop0 rc nv _ (by subst hrc; rfl) (by first | rfl | assumption) Hn')

      have key0 := qpDecSlot_end rc nv4 us.len hul' Hnv4
      try wp_auto
      wp_if_destruct
      all_goals
        first
          | obtain ⟨M, hM⟩ := w64_name_lt Hif
          | obtain ⟨M, hM⟩ := w64_name_nlt Hif
        have key : qpDecSlotSize rc < 2 ^ 63 → sint.Z M = qpDecSlotSize rc := by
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
        · unfold qpDecSlotOwnAt qpDecSlotOwnV
          iexists (raxos.replica.src.Decisions_DecidedSlot.mk st _ us _ _ _)
          isplitl [state Index Ids Proposer unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitl
          · isplitl [HB1]
            · iexists d1; iexact HB1
            isplitl [HUs]
            · iexists du; iexact HUs
            ipureintro; exact ⟨rfl, rfl, Huf⟩
          ipureintro; rfl
        ipureintro
        intro hsz
        exact ⟨key hsz, cacheStore_of_sum M _ _
          (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩

end proof

end EtcdGrove
end Perennial
