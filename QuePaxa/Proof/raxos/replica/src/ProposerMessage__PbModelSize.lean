/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage__PbModelSize.lean` (#37 S4 QuePaxa, pb37-h-qpx5;
`ProposerMessage_Proposal`'s, the strings' loop replaced by `RecorderResponse`'s optional sub-message, the elements
`Decisions`'): cached, the size cache is loaded (from `pbMsg`'s invariant, frozen; from the owned struct, owned) and,
if above 0, returned less one; otherwise each non-zero `int64`'s part (joined with `wp_join`), the `Proposal`'s
(if present: its `PbModelSize(cached)`, under its witness when cached, `qpPm_pStep`), a range loop over
`DecidedSlots` (`PbEncLoop.lean`'s `sizeStep`: each element's size by `ProposerMessage_DecidedSlot`'s
`PbModelSize(cached)`, under its witness when cached, the running sum `qpPmSlotRepSize`, and, uncached, the elements'
witnesses collected), then the unknown fields' length: `qpPmSize`; the cache stored into the level's invariant
(frozen) or struct (owned). The `Proposal`'s witness, uncached, is kept as `HPw` until the end.
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_DecidedSlot__PbModelSize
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

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode EtcdPb QpxPb

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.replica.src.Assumptions]
variable [models_lab.pbcodec.Assumptions]

instance qpPm_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPm_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem qpPm_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

theorem qpPm_iteT' (P : IProp GF) : (if true = true then P else True) ⊢ P := by
  simp only [↓reduceIte]; exact .rfl

/-- The parent's witness split: its own flag, its `Proposal`'s and its elements' witnesses. -/
theorem qpPmFresh_split (l : Loc) (c : QpPmC) (pk : Loc) (ss : GoSlice) (ps : List Loc) (fr : Bool) :
    (l.[raxos.replica.src.ProposerMessage, go!"P"] ↦□ pk : IProp GF) -∗
      l.[raxos.replica.src.ProposerMessage, go!"DecidedSlots"] ↦□ ss -∗ ss ↦*□ ps -∗
      (if fr then qpPmFresh l c else True) -∗
      (if fr then guardF (qpPmSize c) (pbFresh raxos.replica.src.ProposerMessage l c.uf (qpPmSize c)) else True) ∗
      (if fr then qpPmSubFresh pk ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold qpPmFresh
    iintro #HK #HP #HS ⟨#Hpf, %pk', %ss', %ps', #HK', #HP', #HS', #Hsf⟩
    ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HK HK'
    subst e1
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

/-- The present `Proposal`'s witness, from the parent's sub-messages'. -/
theorem qpPmSubFresh_p (pk : Loc) (ps : List Loc) (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) (fr : Bool) :
    (if fr then qpPmSubFresh (GF := GF) pk ps c else True) ⊢ (if fr then qpPmPropFresh pk h else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmSubFresh; rw [hp]; iintro ⟨#H, -⟩; iexact H

theorem qpPmSubFresh_kv (pk : Loc) (ps : List Loc) (c : QpPmC) (j : Nat) (p : Loc) (k : QpPmSlotC)
    (hp : ps[j]? = some p) (hk : c.slots[j]? = some k) (fr : Bool) :
    (if fr then qpPmSubFresh (GF := GF) pk ps c else True) ⊢ (if fr then guardF (qpPmSlotSize k) (qpPmSlotFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmSubFresh
    iintro ⟨-, #H⟩
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmSlotSize b) (qpPmSlotFresh (GF := GF) a b)) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem qpPmSlotFresh_acc_step (ps : List Loc) (ks : List QpPmSlotC) (j : Nat) (p : Loc) (k : QpPmSlotC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmSlotSize e) (qpPmSlotFresh (GF := GF) q e)) -∗
      (⌜P⌝ -∗ guardF (qpPmSlotSize k) (qpPmSlotFresh p k)) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), guardF (qpPmSlotSize e) (qpPmSlotFresh q e)) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem qpPmSlotRecSize_of_mem_le (ks : List QpPmSlotC) (j : Nat) (k : QpPmSlotC) (hk : ks[j]? = some k) :
    qpPmSlotRecSize k ≤ qpPmSlotRepSize ks :=
  qpPmSlotRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem qpPmSlotRepSize_take_le (ks : List QpPmSlotC) (j : Nat) :
    qpPmSlotRepSize (ks.take j) ≤ qpPmSlotRepSize ks := by
  unfold qpPmSlotRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

theorem qpPm_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem qpPm_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

/-- A set `int64` field `f`'s part added to the running sum `A`. -/
theorem qpPm_stX (c : QpPmC) (nv x f : w64) (A : Nat) (hxc : f = x) (hx : ¬ x = 0)
    (hle : A + varSize f ≤ qpPmSize c) (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = A) :
    qpPmSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (A + varSize f : Nat) := by
  intro hb; subst hxc; exact qpPm_varStep nv f A hx (hn hb) (by omega)

/-- An unset `int64` field `f`: nothing added. -/
theorem qpPm_st0 (c : QpPmC) (nv x f : w64) (A : Nat) (hxc : f = x) (hx : x = 0)
    (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = A) :
    qpPmSize c < 2 ^ 63 → sint.Z nv = (A + varSize f : Nat) := by
  intro hb; subst hxc; exact qpPm_var0 nv f A hx (hn hb)

/-- The size before `S`: `sender`'s, `index`'s and the `Proposal`'s. -/
abbrev qpPmPre0 (c : QpPmC) : Nat :=
  0 + varSize c.sender + varSize c.index + EtcdPb.optLenSize (c.p.map qpPmPropSize)

/-- The size before the elements' loop: the scalars' and the `Proposal`'s. -/
abbrev qpPmPre (c : QpPmC) : Nat := qpPmPre0 c + varSize c.s

theorem qpPmSize_eq (c : QpPmC) :
    qpPmSize c = qpPmPre c + qpPmSlotRepSize c.slots + c.uf.length := by
  unfold qpPmSize qpPmPre qpPmPre0; omega

/-- A present `Proposal`'s size bounded by the parent's. -/
theorem qpPm_psize_lt (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) (hb : qpPmSize c < 2 ^ 63) :
    qpPmPropSize h < 2 ^ 63 := by
  unfold qpPmSize at hb
  rw [hp] at hb
  simp only [Option.map_some, EtcdPb.optLenSize] at hb
  omega

/-- No `Proposal`: nothing added. -/
theorem qpPm_pNone (c : QpPmC) (hp : c.p = none) (nv : w64)
    (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.sender + varSize c.index : Nat)) :
    qpPmSize c < 2 ^ 63 → sint.Z nv = (qpPmPre0 c : Nat) := by
  intro hb
  rw [hn hb]
  unfold qpPmPre0
  rw [hp]
  rfl

/-- The present `Proposal`'s tag, size and bytes added to the running sum. -/
theorem qpPm_pStep (c : QpPmC) (h : QpPmPropC) (hp : c.p = some h) (nv k : w64)
    (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = (0 + varSize c.sender + varSize c.index : Nat))
    (hk : qpPmPropSize h < 2 ^ 63 → sint.Z k = qpPmPropSize h) :
    qpPmSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat k) : Int) + k) = (qpPmPre0 c : Nat) := by
  intro hb
  have hs := qpPmSize_eq c
  have hpre : qpPmPre0 c =
      0 + varSize c.sender + varSize c.index + (1 + varintSize (qpPmPropSize h) + qpPmPropSize h) := by
    unfold qpPmPre0; rw [hp]; rfl
  have hpl := qpPm_psize_lt c h hp hb
  unfold qpPmPre at hs
  rw [hpre] at hs ⊢
  rw [sizeStep nv k _ _ (hn hb) (hk hpl) (by omega)]
  push_cast; omega

/-- One element's size added to the running sum. -/
theorem qpPm_loopStep (c : QpPmC) (j : Nat) (k : QpPmSlotC) (hk : c.slots[j]? = some k)
    (nv kw : w64) (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = (qpPmPre c + qpPmSlotRepSize (c.slots.take j) : Nat))
    (hkw : qpPmSlotSize k < 2 ^ 63 → sint.Z kw = qpPmSlotSize k) :
    qpPmSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (qpPmPre c + qpPmSlotRepSize (c.slots.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpPmSlotRepSize_take_le c.slots (j + 1)
  rw [qpPmSlotRepSize_take_succ c.slots j k hk] at hle ⊢
  have hs := qpPmSize_eq c
  have hkr : qpPmSlotRecSize k = 1 + varintSize (qpPmSlotSize k) + qpPmSlotSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((qpPmPre c + qpPmSlotRepSize (c.slots.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem qpPm_loopEnd (c : QpPmC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : qpPmSize c < 2 ^ 63 → sint.Z nv = (qpPmPre c + qpPmSlotRepSize c.slots : Nat)) :
    qpPmSize c < 2 ^ 63 → sint.Z (nv + L) = qpPmSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [qpPmSize_eq] at hb; omega)]
  rw [qpPmSize_eq]
  push_cast; omega

set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpPmRoC_cells l c $$ Hro
  iunfold qpPmRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold qpPmSubs at Hsubs
  icases Hsubs with ⟨%pk, %ss, %ps, #HF1, #HF2, #HP0, #HF3, #HP, #HS, #Hh, #Hks⟩
  ihave ⟨Hpf, #Hsf⟩ := qpPmFresh_split l c pk ss ps fr $$ HP0 HP HS Hfr
  ihave Hpf := guardF_ite fr (qpPmSize c) (pbFresh raxos.replica.src.ProposerMessage l c.uf (qpPmSize c)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.ProposerMessage l c.uf (qpPmSize c)
    (fr && decide (qpPmSize c < 2 ^ 63)) $$ Hpb Hpf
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
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.ProposerMessage l c.uf γ sc o (qpPmSize c)
    (fr && decide (qpPmSize c < 2 ^ 63)) $$ Ho Hset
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
      obtain ⟨hsc, -⟩ := Hfsc (guardFr (hcf rfl) hsz)
      subst hsc
      unfold cacheStore at Hif ⊢
      split
      · rename_i hgt
        simp only [hgt, ↓reduceIte] at Hif
        exact absurd Hif (by simp)
      · rename_i hle
        simp only [hle, ↓reduceIte] at Hif
        word
    · iintro %h; cases h
  -- the size: the scalars, the `Proposal` and the elements, then the unknown fields
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, y, oh, z, ks, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Priority`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.sender : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `ProposerId`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize rc.sender + varSize rc.index : Nat)⌝)
      with [n m] as ⟨%nv2, n, m, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  all_goals rcases oh with _ | h
  all_goals simp only [optQpPmProp] at Huf Hul ⊢
  -- `P`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto
       have hp : rc.p = none := by subst hrc; rfl
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "HPw" ∷ (match rc.p with | none => True | some k => qpPmPropFresh null k) ∗
           "%HnP" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = qpPmPre0 rc⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         isplitr
         · rw [hp]; itrivial
         ipureintro
         exact qpPm_pNone rc hp _ Hnv2
       icases HN with ⟨%nvP, n, HPw, %HnP⟩)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpPmPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       ihave #Hhf := qpPmSubFresh_p pk ps _ h rfl fr $$ Hsf
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       wp_apply (wp_PropSize pk h _ fr hcf) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto
       have hp : rc.p = some h := by subst hrc; rfl
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "HPw" ∷ (match rc.p with | none => True | some k => qpPmPropFresh pk k) ∗
           "%HnP" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = qpPmPre0 rc⌝ : IProp GF) $$ [n Hhfr]
       · iexists _
         iframe n
         isplitl [Hhfr]
         · rw [hp]
           dsimp only
           first
             | (iapply Hhfr; ipureintro; first | rfl | trivial)
             | (have hfr := hcf rfl; subst hfr; iapply qpPm_iteT'; iexact Hhf)
         ipureintro
         exact qpPm_pStep rc h hp _ k1 Hnv2 Hk1
       icases HN with ⟨%nvP, n, HPw, %HnP⟩)
  -- `ThreadId`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv3 = (qpPmPre0 rc + varSize rc.s : Nat)⌝)
      with [n m] as ⟨%nv3, n, m, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
  all_goals
    have Hn1 : qpPmSize rc < 2 ^ 63 →
        sint.Z nv3 = (qpPmPre rc + qpPmSlotRepSize (rc.slots.take 0) : Nat) := by
      intro hb; rw [Hnv3 hb]; simp [qpPmSlotRepSize]
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.slots = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmSlotSize e) (qpPmSlotFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPre rc + qpPmSlotRepSize (rc.slots.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨by omega, Hn1⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmSubFresh_kv _ ps _ j p en hp hen fr $$ Hsf
      ihave #Hxf := guardF_ite fr (qpPmSlotSize en) (qpPmSlotFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en _ (fr && decide (qpPmSlotSize en < 2 ^ 63))) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSize rc < 2 ^ 63 → qpPmSlotSize en < 2 ^ 63 := by
        intro hb
        have := qpPmSlotRecSize_of_mem_le rc.slots j en hen'
        rw [qpPmSize_eq] at hb
        unfold qpPmSlotRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmSlotFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxg)
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPm_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr (hcf rfl) hb)) hb | exact Hkw trivial hb | exact Hkw hb)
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
      have hrk : rc.slots = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmSize rc < 2 ^ 63 → sint.Z nv = (qpPmPre rc + qpPmSlotRepSize rc.slots : Nat) := by
        rw [hrk]; exact Hn
      have key := qpPm_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set raxos.replica.src.ProposerMessage l _ γ sc' o' _ _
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
            | (unfold qpPmFresh
               isplitl [Hrf]
               · iapply guardF_intro
                 iintro %h1
                 unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact h1
               iexists _, _, _
               iframe HP0 HP HS
               unfold qpPmSubFresh
               first
                 | (isplitl [HPw]
                    · iexact HPw)
                 | (isplitl []
                    · first | itrivial | (dsimp only; itrivial) | (rw [‹_ = none›]; itrivial))
               iapply Hacc
               ipureintro; first | rfl | trivial)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem qpPmOwnPre_split (sc : w32) (pk : Loc) (ps : List Loc) (c : QpPmC) (cached : Bool) :
    (if cached then ⌜qpPmSize c < 2 ^ 63 → sc = cacheStore (qpPmSize c)⌝ ∗ qpPmSubFresh (GF := GF) pk ps c
      else True) ⊢
      ⌜cached = true → qpPmSize c < 2 ^ 63 → sc = cacheStore (qpPmSize c)⌝ ∗
        (if cached then qpPmSubFresh pk ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_PropSize : QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_DecidedSlot.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc pk ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := qpPmOwnPre_split sc pk ps c cached $$ Hpre
  iunfold qpPmOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, #Hh, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hX1, hX2, hpk, hX3, hss, hsc, Huf⟩ := Hv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, SC, us, X1, X2, PK, X3, SS⟩
  simp only at hss hsc Hul hX1 hX2 hX3 hpk ⊢
  subst SS SC X1 X2 X3 PK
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
    · unfold qpPmOwnP
      iexists (raxos.replica.src.ProposerMessage.mk st _ us _ _ pk _ ss)
      isplitl [state Sender Index P S DecidedSlots unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
      iframe Hh Hks
      isplitl [HS]
      · iexists ds; iexact HS
      iexists du; iexact HUs
    isplitr
    · ipureintro
      intro hsz
      have hsc := hsc hsz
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
    · iexact Hsf
  -- the size: the scalars, the `Proposal` and the elements, then the unknown fields
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, y, oh, z, ks, u⟩
  all_goals try simp only at Huf Hul Hll ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Priority`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Sender" ∷ l.[raxos.replica.src.ProposerMessage, go!"Sender"] ↦ x ∗
        "%Hnv1" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.sender : Nat)⌝)
      with [n m Sender] as ⟨%nv1, n, m, Sender, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPm_stX rc nv0 _ rc.sender _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hn0)
             | exact qpPm_st0 rc nv0 _ rc.sender _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `ProposerId`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "Index" ∷ l.[raxos.replica.src.ProposerMessage, go!"Index"] ↦ y ∗
        "%Hnv2" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize rc.sender + varSize rc.index : Nat)⌝)
      with [n m Index] as ⟨%nv2, n, m, Index, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPm_stX rc nv1 _ rc.index _ (by subst hrc; rfl) _g (by unfold qpPmSize; omega) Hnv1)
             | exact qpPm_st0 rc nv1 _ rc.index _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  all_goals rcases oh with _ | h
  all_goals simp only [optQpPmProp] at Huf Hul ⊢
  -- `P`
  all_goals first
    | (icases Hh with %Hph
       subst Hph
       try wp_auto
       have hp : rc.p = none := by subst hrc; rfl
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "HPw" ∷ (match rc.p with | none => True | some k => qpPmPropFresh null k) ∗
           "%HnP" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = qpPmPre0 rc⌝ : IProp GF) $$ [n]
       · iexists _
         iframe
         isplitr
         · rw [hp]; itrivial
         ipureintro
         exact qpPm_pNone rc hp _ Hnv2
       icases HN with ⟨%nvP, n, HPw, %HnP⟩)
    | (ihave %Hphn : ⌜pk ≠ null⌝ $$ [Hh]
       · iunfold qpPmPropRoC at Hh; icases Hh with ⟨%H, -⟩; ipureintro; exact H
       try wp_auto
       try simp only [decide_eq_false Hphn, Bool.not_false]
       try wp_auto
       first
         | ihave #Hhf := qpPmSubFresh_p pk ps _ h rfl _ $$ Hsf
         | (ihave #Hsf2 := qpPm_iteT _ $$ Hsf
            ihave #Hhf := qpPmSubFresh_p pk ps _ h rfl true $$ Hsf2)
         | ihave #Hhf := qpPm_iteF (qpPmPropFresh (GF := GF) pk h)
       first
         | wp_apply (wp_PropSize pk h true true (fun _ => rfl)) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
         | wp_apply (wp_PropSize pk h false false (fun h => by cases h)) $$ [$Hpkg $Hh $Hhf] as %k1 ⟨%Hk1, Hhfr⟩
       wp_apply wp_SizeVarint
       try wp_auto
       have hp : rc.p = some h := by subst hrc; rfl
       ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
           "HPw" ∷ (match rc.p with | none => True | some k => qpPmPropFresh pk k) ∗
           "%HnP" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv = qpPmPre0 rc⌝ : IProp GF) $$ [n Hhfr]
       · iexists _
         iframe n
         isplitl [Hhfr]
         · rw [hp]
           dsimp only
           first
             | (iapply Hhfr; ipureintro; first | rfl | trivial)
             | (iapply qpPm_iteT'; iexact Hhf) | iexact Hhf
         ipureintro
         exact qpPm_pStep rc h hp _ k1 Hnv2 Hk1
       icases HN with ⟨%nvP, n, HPw, %HnP⟩)
  -- `ThreadId`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "S" ∷ l.[raxos.replica.src.ProposerMessage, go!"S"] ↦ z ∗
        "%Hnv3" ∷ ⌜qpPmSize rc < 2 ^ 63 → sint.Z nv3 = (qpPmPre0 rc + varSize rc.s : Nat)⌝)
      with [n m S] as ⟨%nv3, n, m, S, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPm_stX rc nvP _ rc.s _ (by subst hrc; rfl) _g (by unfold qpPmSize qpPmPre0; omega) HnP)
             | exact qpPm_st0 rc nvP _ rc.s _ (by subst hrc; rfl) (by first | rfl | assumption) HnP)
  all_goals
    have Hn1 : qpPmSize rc < 2 ^ 63 →
        sint.Z nv3 = (qpPmPre rc + qpPmSlotRepSize (rc.slots.take 0) : Nat) := by
      intro hb; rw [Hnv3 hb]; simp [qpPmSlotRepSize]
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.slots = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmSlotSize e) (qpPmSlotFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPre rc + qpPmSlotRepSize (rc.slots.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
    · iexists 0, _, _
      iframe
      isplitr
      · iintro -
        simp only [List.take_zero]
        iapply BigSepL2.bigSepL2_nil.2; itrivial
      ipureintro
      exact ⟨by omega, Hn1⟩
    wp_for HI
    by_cases hj : j < ks.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j ss.len Hsl.2 (by omega)
      simp only [decide_eq_true hc, ↓reduceIte]
      try simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [h0, hc, _root_.and_self, ↓reduceIte]
      obtain ⟨p, hp⟩ : ∃ p, ps[j]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨en, hen⟩ : ∃ en, ks[j]? = some en := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmSlotRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | (ihave #Hxg := qpPmSubFresh_kv _ ps _ j p en hp hen _ $$ Hsf
           ihave #Hxf := guardF_ite _ (qpPmSlotSize en) (qpPmSlotFresh p en) $$ Hxg)
        | (ihave #Hsf' := Hsf
           iunfold qpPmSubFresh at Hsf'
           icases Hsf' with ⟨-, #H⟩
           ihave #Hxg := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmSlotSize b) (qpPmSlotFresh (GF := GF) a b)) hp hen) $$ H
           ihave #Hxt := qpPm_iteT _ $$ Hxg
           ihave #Hxf := guardF_ite true (qpPmSlotSize en) (qpPmSlotFresh p en) $$ Hxt)
        | ihave #Hxf := qpPm_iteF (qpPmSlotFresh (GF := GF) p en)
      first
        | wp_apply (wp_SlotSize p en true (true && decide (qpPmSlotSize en < 2 ^ 63))) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
        | wp_apply (wp_SlotSize p en false false) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.slots[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmSize rc < 2 ^ 63 → qpPmSlotSize en < 2 ^ 63 := by
        intro hb
        have := qpPmSlotRecSize_of_mem_le rc.slots j en hen'
        rw [qpPmSize_eq] at hb
        unfold qpPmSlotRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmSlotFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
          | iexact Hxg
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPm_loopStep rc j en hen' nv kw Hn
        (fun hb => by first | exact Hkw (Or.inl rfl) hb | exact Hkw (Or.inr (guardFr rfl hb)) hb | exact Hkw trivial hb | exact Hkw hb)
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
      have hrk : rc.slots = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmSize rc < 2 ^ 63 → sint.Z nv = (qpPmPre rc + qpPmSlotRepSize rc.slots : Nat) := by
        rw [hrk]; exact Hn
      have key := qpPm_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state Sender Index P S DecidedSlots unknownFields sizeCache HUs HS]
        · unfold qpPmOwnP
          iexists (raxos.replica.src.ProposerMessage.mk st _ us _ _ _ _ _)
          isplitl [state Sender Index P S DecidedSlots unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Huf⟩
          isplitr
          · first
              | iexact Hh
              | (simp only [optQpPmProp]; iexact Hh)
              | (simp only [optQpPmProp]; ipureintro; rfl)
              | (dsimp only [optQpPmProp]; ipureintro; rfl)
              | (ipureintro; rfl)
          isplitl [HS]
          · iexists ds; iexact HS
          isplitr
          · iexact Hks
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · first
            | iexact Hsf
            | (unfold qpPmSubFresh
               first
                 | (isplitl [HPw]
                    · iexact HPw)
                 | (isplitl []
                    · first | itrivial | (dsimp only; itrivial) | (rw [‹_ = none›]; itrivial))
               iapply Hacc
               ipureintro; first | rfl | trivial)

end proof

end EtcdGrove
end Perennial
