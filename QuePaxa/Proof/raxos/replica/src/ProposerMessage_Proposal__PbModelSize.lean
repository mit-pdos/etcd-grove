/-
The proof of `QuePaxa/Spec/raxos/replica/src/ProposerMessage_Proposal__PbModelSize.lean` (`RecorderResponse.Proposal`'s
scalars and strings, then `DecideResponse`'s elements): cached, the size cache is loaded (from `pbMsg`'s invariant,
frozen; from the owned struct, owned) and, if above 0, returned less one; otherwise each non-zero `int64`'s part
(joined with `wp_join`), a range loop over `Ids` (each string's tag, length and bytes: `bytesRepSize`), a range loop
over `ClientBatches` (`PbEncLoop.lean`'s `sizeStep`: each element's size by `ProposerMessage_ClientBatch`'s
`PbModelSize(cached)`, under its witness when cached, the running sum `qpPmBatchRepSize`, and, uncached, the
elements' witnesses collected), then the unknown fields' length: `qpPmPropSize`; the cache stored into the level's
invariant (frozen) or struct (owned).
-/
module

public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_Proposal__PbModelSize
public import QuePaxa.Spec.raxos.replica.src.ProposerMessage_ClientBatch__PbModelSize
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base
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

instance qpPmProp_ite_persistent' (P Q : IProp GF) [Persistent P] [Persistent Q] (b : Bool) :
    Persistent (if b = true then P else Q) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem qpPmProp_iteT (P : IProp GF) : P ⊢ if true = true then P else True := by
  simp only [↓reduceIte]; exact .rfl

theorem qpPmProp_iteF (P : IProp GF) : ⊢ if false = true then P else True := by
  simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro

/-- The parent's witness split: its own flag and its elements' witnesses. -/
theorem qpPmPropFresh_split (l : Loc) (c : QpPmPropC) (ss : GoSlice) (ps : List Loc)
    (fr : Bool) :
    (l.[raxos.replica.src.ProposerMessage_Proposal, go!"ClientBatches"] ↦□ ss : IProp GF) -∗ ss ↦*□ ps -∗
      (if fr then qpPmPropFresh l c else True) -∗
      (if fr then guardF (qpPmPropSize c) (pbFresh raxos.replica.src.ProposerMessage_Proposal l c.uf (qpPmPropSize c)) else True) ∗
      (if fr then qpPmPropSubFresh ps c else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - - -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold qpPmPropFresh
    iintro #HP #HS ⟨#Hpf, %ss', %ps', #HP', #HS', #Hsf⟩
    ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HP HP'
    subst e2
    ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HS HS'
    subst e3
    iframe Hpf Hsf

theorem qpPmPropSubFresh_kv (ps : List Loc) (c : QpPmPropC) (j : Nat) (p : Loc) (k : QpPmBatchC)
    (hp : ps[j]? = some p) (hk : c.batches[j]? = some k) (fr : Bool) :
    (if fr then qpPmPropSubFresh (GF := GF) ps c else True) ⊢ (if fr then guardF (qpPmBatchSize k) (qpPmBatchFresh p k) else True) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro -; itrivial
  · simp only [↓reduceIte]; unfold qpPmPropSubFresh
    iintro #H
    iapply (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmBatchSize b) (qpPmBatchFresh (GF := GF) a b)) hp hk)
    iexact H

/-- The collected witnesses, one element more. -/
theorem qpPmBatchFresh_acc_step (ps : List Loc) (ks : List QpPmBatchC) (j : Nat) (p : Loc) (k : QpPmBatchC) (P : Prop)
    (hp : ps[j]? = some p) (hk : ks[j]? = some k) :
    (⌜P⌝ -∗ [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmBatchSize e) (qpPmBatchFresh (GF := GF) q e)) -∗
      (⌜P⌝ -∗ guardF (qpPmBatchSize k) (qpPmBatchFresh p k)) -∗
      (⌜P⌝ -∗ [∗list] q;e ∈ ps.take (j + 1);ks.take (j + 1), guardF (qpPmBatchSize e) (qpPmBatchFresh q e)) := by
  iintro Hacc Hel %h
  ihave A := Hacc $$ %h
  ihave B := Hel $$ %h
  rw [List.take_add_one, List.take_add_one, hp, hk]
  simp only [Option.toList_some]
  iapply BigSepL2.bigSepL2_snoc.2
  iframe

theorem qpPmBatchRecSize_of_mem_le (ks : List QpPmBatchC) (j : Nat) (k : QpPmBatchC) (hk : ks[j]? = some k) :
    qpPmBatchRecSize k ≤ qpPmBatchRepSize ks :=
  qpPmBatchRepSize_mem_le ks k (List.mem_of_getElem? hk)

theorem qpPmBatchRepSize_take_le (ks : List QpPmBatchC) (j : Nat) : qpPmBatchRepSize (ks.take j) ≤ qpPmBatchRepSize ks := by
  unfold qpPmBatchRepSize
  conv => rhs; rw [← List.take_append_drop j ks]
  rw [List.map_append, List.sum_append]; omega

theorem qpPmProp_varStep (nv x : w64) (A : Nat) (hx : ¬ x = 0) (hn : sint.Z nv = A)
    (hb : A + varSize x < 2 ^ 63) :
    sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) = (A + varSize x : Nat) := by
  have hv : varSize x = 1 + varintSize (uint.nat x) := by unfold varSize; rw [if_neg hx]
  rw [hv] at hb ⊢
  rw [sizeStep1 nv x A hn (by rw [show (uint.Z x).toNat = uint.nat x from rfl]; omega)]
  rw [show (uint.Z x).toNat = uint.nat x from rfl]
  push_cast; omega

theorem qpPmProp_var0 (nv x : w64) (A : Nat) (hx : x = 0) (hn : sint.Z nv = A) :
    sint.Z nv = (A + varSize x : Nat) := by
  rw [hn]; simp [varSize, hx]

theorem qpPmProp_size_eq (c : QpPmPropC) :
    qpPmPropSize c = 0 + varSize c.priority + varSize c.proposerId + varSize c.threadId + bytesRepSize c.ids +
      qpPmBatchRepSize c.batches + c.uf.length := by
  unfold qpPmPropSize; omega

/-- A set `int64` field `f`'s part added to the running sum `A`. -/
theorem qpPmProp_stX (c : QpPmPropC) (nv x f : w64) (A : Nat) (hxc : f = x) (hx : ¬ x = 0)
    (hle : A + varSize f ≤ qpPmPropSize c) (hn : qpPmPropSize c < 2 ^ 63 → sint.Z nv = A) :
    qpPmPropSize c < 2 ^ 63 → sint.Z (nv + W64 1 + W64 (varintSize (uint.nat x) : Int)) =
      (A + varSize f : Nat) := by
  intro hb; subst hxc; exact qpPmProp_varStep nv f A hx (hn hb) (by omega)

/-- An unset `int64` field `f`: nothing added. -/
theorem qpPmProp_st0 (c : QpPmPropC) (nv x f : w64) (A : Nat) (hxc : f = x) (hx : x = 0)
    (hn : qpPmPropSize c < 2 ^ 63 → sint.Z nv = A) :
    qpPmPropSize c < 2 ^ 63 → sint.Z nv = (A + varSize f : Nat) := by
  intro hb; subst hxc; exact qpPmProp_var0 nv f A hx (hn hb)

/-- The scalars' part. -/
abbrev qpPmPropPre0 (c : QpPmPropC) : Nat := 0 + varSize c.priority + varSize c.proposerId + varSize c.threadId

/-- One element's part added to the running sum. -/
theorem qpPmProp_idsStep (c : QpPmPropC) (j : Nat) (k : List w8) (hk : c.ids[j]? = some k) (nv : w64)
    (hn : qpPmPropSize c < 2 ^ 63 → sint.Z nv = (qpPmPropPre0 c + bytesRepSize (c.ids.take j) : Nat)) :
    qpPmPropSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat (W64 k.length)) : Int) + W64 k.length) =
        (qpPmPropPre0 c + bytesRepSize (c.ids.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpStrRepSize_take_le c.ids (j + 1)
  rw [bytesRepSize_take_succ c.ids j k hk] at hle ⊢
  have hkr : bytesRecSize k = 1 + varintSize k.length + k.length := rfl
  rw [hkr] at hle ⊢
  have hs := qpPmProp_size_eq c
  have hp : qpPmPropPre0 c = 0 + varSize c.priority + varSize c.proposerId + varSize c.threadId := rfl
  have hk63 : k.length < 2 ^ 63 := by omega
  have hLz : sint.Z (W64 k.length) = k.length := by word
  rw [sizeStep nv (W64 k.length) _ _ (hn hb) hLz (by omega)]
  push_cast; omega


/-- The size before the elements' loop: the scalars' and the strings'. -/
abbrev qpPmPropPre (c : QpPmPropC) : Nat := qpPmPropPre0 c + bytesRepSize c.ids

theorem qpPmPropSize_eq (c : QpPmPropC) :
    qpPmPropSize c = qpPmPropPre c + qpPmBatchRepSize c.batches + c.uf.length := by
  unfold qpPmPropSize qpPmPropPre qpPmPropPre0; omega

/-- One element's size added to the running sum. -/
theorem qpPmProp_loopStep (c : QpPmPropC) (j : Nat) (k : QpPmBatchC) (hk : c.batches[j]? = some k)
    (nv kw : w64) (hn : qpPmPropSize c < 2 ^ 63 → sint.Z nv = (qpPmPropPre c + qpPmBatchRepSize (c.batches.take j) : Nat))
    (hkw : qpPmBatchSize k < 2 ^ 63 → sint.Z kw = qpPmBatchSize k) :
    qpPmPropSize c < 2 ^ 63 →
      sint.Z (nv + W64 1 + W64 (varintSize (uint.nat kw) : Int) + kw) =
        (qpPmPropPre c + qpPmBatchRepSize (c.batches.take (j + 1)) : Nat) := by
  intro hb
  have hle := qpPmBatchRepSize_take_le c.batches (j + 1)
  rw [qpPmBatchRepSize_take_succ c.batches j k hk] at hle ⊢
  have hs := qpPmPropSize_eq c
  have hkr : qpPmBatchRecSize k = 1 + varintSize (qpPmBatchSize k) + qpPmBatchSize k := rfl
  rw [hkr] at hle ⊢
  have hn' : sint.Z nv = ((qpPmPropPre c + qpPmBatchRepSize (c.batches.take j) : Nat) : Int) := hn hb
  rw [sizeStep nv kw _ _ hn' (hkw (by omega)) (by omega)]
  push_cast; omega

/-- The size after the loop and the unknown fields. -/
theorem qpPmProp_loopEnd (c : QpPmPropC) (nv : w64) (L : w64) (hL : uint.nat L = c.uf.length)
    (hn : qpPmPropSize c < 2 ^ 63 → sint.Z nv = (qpPmPropPre c + qpPmBatchRepSize c.batches : Nat)) :
    qpPmPropSize c < 2 ^ 63 → sint.Z (nv + L) = qpPmPropSize c := by
  intro hb
  rw [models_lab.pbcodec.w64OfNat L c.uf.length hL]
  rw [sizeAdd nv _ _ (hn hb) (by rw [qpPmPropSize_eq] at hb; omega)]
  rw [qpPmPropSize_eq]
  push_cast; omega


set_option goose.wp.extras true

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_Proposal.PbModelSize.wp_proof
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelSize.spec (GF := GF) (hG := hG) := by
  intro l c cached fr hcf
  wp_start as ⟨#Hro, Hfr⟩
  ihave #Hcells := qpPmPropRoC_cells l c $$ Hro
  iunfold qpPmPropRoC at Hro
  icases Hro with ⟨%Hl, #Hsubs, #Hpb, %Huf⟩
  iunfold qpPmPropSubs at Hsubs
  icases Hsubs with ⟨%s1, %ss, %ps, #Hf, #HB1, #HP, #HS, #Hks⟩
  iunfold qpPmPropFields at Hf
  icases Hf with ⟨#HF1, #HF2, #HF3, #HF4⟩
  ihave ⟨Hpf, #Hsf⟩ := qpPmPropFresh_split l c ss ps fr $$ HP HS Hfr
  ihave Hpf := guardF_ite fr (qpPmPropSize c) (pbFresh raxos.replica.src.ProposerMessage_Proposal l c.uf (qpPmPropSize c)) $$ Hpf
  ihave ⟨%γ, #Hinv, Hset⟩ := pbFresh_opt raxos.replica.src.ProposerMessage_Proposal l c.uf (qpPmPropSize c)
    (fr && decide (qpPmPropSize c < 2 ^ 63)) $$ Hpb Hpf
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  iunfold pbCacheInv at Hinv
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HB1
  cases cached
  all_goals (wp_auto; simp only [decide_eq_false Hl]; wp_auto)
  rotate_left
  -- cached (so under the witness): the size cache, from the invariant
  wp_apply (wp_LoadInt32 _ (DFrac.own 1))
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%st, %sc, %o, Hst, Hsc, Ho⟩
  ihave ⟨Ho, %Hfsc⟩ := pbCacheSt_opt raxos.replica.src.ProposerMessage_Proposal l c.uf γ sc o (qpPmPropSize c)
    (fr && decide (qpPmPropSize c < 2 ^ 63)) $$ Ho Hset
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
  -- the size: the scalars, the strings and the elements, then the unknown fields
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, y, z, kl, ks, u⟩
  all_goals try simp only at Huf Hul Hll Hsl1 ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Priority`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv1" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.priority : Nat)⌝)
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
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `ProposerId`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv2" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize rc.priority + varSize rc.proposerId : Nat)⌝)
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
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- `ThreadId`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "%Hnv3" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize rc.priority + varSize rc.proposerId + varSize rc.threadId : Nat)⌝)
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
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜qpPmPropSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPropPre0 rc + bytesRepSize (rc.ids.take j) : Nat)⌝ : IProp GF) $$ [i n e]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv3 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j s1.len Hsl1.2 (by omega)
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
      exact qpPmProp_idsStep rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j s1.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk1 : rc.ids = kl := by subst hrc; rfl
    have Hn1 : qpPmPropSize rc < 2 ^ 63 →
        sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize (rc.batches.take 0) : Nat) := by
      intro hb; have h1 := Hn hb; rw [hrk1, List.take_length] at h1
      rw [h1]; simp [qpPmPropPre, qpPmBatchRepSize, hrk1]
    clear Hn Hj hj hc
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗
        "Hacc" ∷ (⌜rc.batches = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmBatchSize e) (qpPmBatchFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmPropSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize (rc.batches.take j) : Nat)⌝ : IProp GF) $$ [i n e]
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
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmBatchRoC (GF := GF) a b) hp hen $$ Hks
      ihave #Hxg := qpPmPropSubFresh_kv ps _ j p en hp hen fr $$ Hsf
      ihave #Hxf := guardF_ite fr (qpPmBatchSize en) (qpPmBatchFresh p en) $$ Hxg
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps DFrac.discard p h0) as Hs
      · isplitr
        · iexact HS
        ipureintro; rw [hsj]; exact hp
      try wp_auto
      wp_apply (wp_SlotSize p en _ (fr && decide (qpPmBatchSize en < 2 ^ 63)) (fun h h' => guardFr (hcf h) h')) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmPropSize rc < 2 ^ 63 → qpPmBatchSize en < 2 ^ 63 := by
        intro hb
        have := qpPmBatchRecSize_of_mem_le rc.batches j en hen'
        rw [qpPmPropSize_eq] at hb
        unfold qpPmBatchRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmBatchFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (have hfr := hcf rfl; subst hfr; simp only [↓reduceIte]; iexact Hxg)
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPmProp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.batches = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmPropSize rc < 2 ^ 63 → sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize rc.batches : Nat) := by
        rw [hrk]; exact Hn
      have key := qpPmProp_loopEnd rc nv us.len hul' Hn'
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
        imod pbCacheSt_store_set raxos.replica.src.ProposerMessage_Proposal l _ γ sc' o' _ _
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
            | (unfold qpPmPropFresh
               isplitl [Hrf]
               · iapply guardF_intro
                 iintro %h1
                 unfold pbFresh pbCacheInv
                 iexists γ
                 iframe Hinv
                 iapply Hrf
                 ipureintro; exact h1
               iexists _, _
               iframe HP HS
               unfold qpPmPropSubFresh
               iapply Hacc
               ipureintro; first | rfl | trivial)

/-- The owned call's freshness premise split: the cache's value and the sub-messages' witnesses. -/
theorem qpPmPropOwnPre_split (sc : w32) (ps : List Loc) (c : QpPmPropC) (cached : Bool) :
    (if cached then ⌜qpPmPropSize c < 2 ^ 63 → sc = cacheStore (qpPmPropSize c)⌝ ∗ qpPmPropSubFresh (GF := GF) ps c
      else True) ⊢
      ⌜cached = true → qpPmPropSize c < 2 ^ 63 → sc = cacheStore (qpPmPropSize c)⌝ ∗
        (if cached then qpPmPropSubFresh ps c else True) := by
  cases cached
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl
    · ipureintro; intro h; cases h
    · itrivial
  · simp only [↓reduceIte]; iintro ⟨%H, #Hs⟩; iframe Hs; ipureintro; intro _; exact H

set_option maxHeartbeats 400000000 in
theorem QpxProposerMessage_Proposal.PbModelSize.wp_proofOwned
    (wp_SizeVarint : models_lab.pbcodec.SizeVarint.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_StoreInt32 : sync.atomic.StoreInt32.spec (GF := GF) (hG := hG))
    (wp_SlotSize : QpxProposerMessage_ClientBatch.PbModelSize.spec (GF := GF) (hG := hG)) :
    QpxProposerMessage_Proposal.PbModelSize.specOwned (GF := GF) (hG := hG) := by
  intro l c sc ss ps cached
  wp_start as ⟨Hown, Hpre⟩
  ihave ⟨%Hsc0, #Hsf⟩ := qpPmPropOwnPre_split sc ps c cached $$ Hpre
  iunfold qpPmPropOwnP at Hown
  icases Hown with ⟨%sv, Hl, %Hv, %Hvs, ⟨%d1, HB1⟩, ⟨%ds, HS⟩, #Hks, ⟨%du, HUs⟩⟩
  obtain ⟨hss, hsc, Huf⟩ := Hv
  obtain ⟨hX1, hX2, hX3⟩ := Hvs
  ihave %Hsl1 := ownSlice_len _ _ _ $$ HB1
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  ihave %Hsl := ownSlice_len _ _ _ $$ HS
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hks
  icases typedPointsto_not_null_dup _ _ _ $$ Hl with ⟨Hl, %Hl0⟩
  rcases sv with ⟨st, S, us, X1, X2, X3, IDS, SS⟩
  simp only at hss hsc Hul hX1 hX2 hX3 Hsl1 ⊢
  subst SS S X1 X2 X3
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
    · unfold qpPmPropOwnP
      iexists (raxos.replica.src.ProposerMessage_Proposal.mk st _ us _ _ _ IDS ss)
      isplitl [state Priority ProposerId ThreadId Ids ClientBatches unknownFields sizeCache]
      · iapply typedPointsto_combine _ _ _ Hl0
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro; exact ⟨rfl, rfl, Huf⟩
      isplitr
      · ipureintro; exact ⟨rfl, rfl, rfl⟩
      isplitl [HB1]
      · iexists d1; iexact HB1
      iframe Hks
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
  -- the size: the scalars, the strings and the elements, then the unknown fields
  all_goals obtain ⟨rc, hrc⟩ : ∃ rc, rc = c := ⟨c, rfl⟩
  all_goals rcases c with ⟨x, y, z, kl, ks, u⟩
  all_goals try simp only at Huf Hul Hll Hsl1 ⊢
  all_goals try wp_auto
  -- the size so far: none
  all_goals
    ihave HN : (∃ nv : w64, "n" ∷ n_ptr ↦ nv ∗
        "%Hn0" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv = 0⌝ : IProp GF) $$ [n]
    · iexists _
      iframe
      ipureintro
      intro _; rfl
    icases HN with ⟨%nv0, n, %Hn0⟩
  -- `Priority`
  all_goals
    wp_join iprop(∃ nv1 : w64, "n" ∷ n_ptr ↦ nv1 ∗ "m" ∷ m_ptr ↦ l ∗
        "Priority" ∷ l.[raxos.replica.src.ProposerMessage_Proposal, go!"Priority"] ↦ x ∗
        "%Hnv1" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv1 = (0 + varSize rc.priority : Nat)⌝)
      with [n m Priority] as ⟨%nv1, n, m, Priority, %Hnv1⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ x = 0 := (by assumption); exact qpPmProp_stX rc nv0 _ rc.priority _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hn0)
             | exact qpPmProp_st0 rc nv0 _ rc.priority _ (by subst hrc; rfl) (by first | rfl | assumption) Hn0)
  -- `ProposerId`
  all_goals
    wp_join iprop(∃ nv2 : w64, "n" ∷ n_ptr ↦ nv2 ∗ "m" ∷ m_ptr ↦ l ∗
        "ProposerId" ∷ l.[raxos.replica.src.ProposerMessage_Proposal, go!"ProposerId"] ↦ y ∗
        "%Hnv2" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv2 = (0 + varSize rc.priority + varSize rc.proposerId : Nat)⌝)
      with [n m ProposerId] as ⟨%nv2, n, m, ProposerId, %Hnv2⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ y = 0 := (by assumption); exact qpPmProp_stX rc nv1 _ rc.proposerId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv1)
             | exact qpPmProp_st0 rc nv1 _ rc.proposerId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv1)
  -- `ThreadId`
  all_goals
    wp_join iprop(∃ nv3 : w64, "n" ∷ n_ptr ↦ nv3 ∗ "m" ∷ m_ptr ↦ l ∗
        "ThreadId" ∷ l.[raxos.replica.src.ProposerMessage_Proposal, go!"ThreadId"] ↦ z ∗
        "%Hnv3" ∷ ⌜qpPmPropSize rc < 2 ^ 63 → sint.Z nv3 = (0 + varSize rc.priority + varSize rc.proposerId + varSize rc.threadId : Nat)⌝)
      with [n m ThreadId] as ⟨%nv3, n, m, ThreadId, %Hnv3⟩
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
    · first
        | (wp_apply wp_SizeVarint; try wp_auto)
        | skip
      first | wp_join_done | skip
      first
        | (iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
        | (isplitr
           · ipureintro; rfl
           iexists _
           iframe
           ipureintro
           first
             | (have _g : ¬ z = 0 := (by assumption); exact qpPmProp_stX rc nv2 _ rc.threadId _ (by subst hrc; rfl) _g (by unfold qpPmPropSize; omega) Hnv2)
             | exact qpPmProp_st0 rc nv2 _ rc.threadId _ (by subst hrc; rfl) (by first | rfl | assumption) Hnv2)
  -- `Ids`
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : GoString), "i1" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e1" ∷ e_ptr ↦ ev ∗ "HB1" ∷ IDS ↦*{d1} kl ∗
        "%Hj" ∷ ⌜j ≤ kl.length⌝ ∗
        "%Hn" ∷ ⌜qpPmPropSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPropPre0 rc + bytesRepSize (rc.ids.take j) : Nat)⌝ : IProp GF) $$ [i n e HB1]
    · iexists 0, _, _
      iframe
      ipureintro
      exact ⟨by omega, fun hb => by rw [Hnv3 hb]; simp [bytesRepSize]⟩
    wp_for HI
    by_cases hj : j < kl.length
    · obtain ⟨hc, h0, hsj, hw⟩ := rangeIdx_lt j IDS.len Hsl1.2 (by omega)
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
      exact qpPmProp_idsStep rc j en (by subst hrc; exact hen) nv Hn
    have hc := rangeIdx_end j IDS.len Hsl1.2 (by omega) (by omega)
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hft : (#false : val) ≠ #true := fun h => absurd (GoGlobalContext.intoVal_inj_bool h) (by decide)
    try simp only [hft, _root_.decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
    have hjl : j = kl.length := by omega
    subst hjl
    have hrk1 : rc.ids = kl := by subst hrc; rfl
    have Hn1 : qpPmPropSize rc < 2 ^ 63 →
        sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize (rc.batches.take 0) : Nat) := by
      intro hb; have h1 := Hn hb; rw [hrk1, List.take_length] at h1
      rw [h1]; simp [qpPmPropPre, qpPmBatchRepSize, hrk1]
    clear Hn Hj hj hc
    try wp_auto
  -- the elements
  all_goals
    ihave HI : (∃ (j : Nat) (nv : w64) (ev : Loc), "i" ∷ i_ptr ↦ W64 j ∗ "n" ∷ n_ptr ↦ nv ∗
        "e" ∷ e_ptr ↦ ev ∗ "HS" ∷ ss ↦*{ds} ps ∗
        "Hacc" ∷ (⌜rc.batches = ks⌝ -∗
          [∗list] q;e ∈ ps.take j;ks.take j, guardF (qpPmBatchSize e) (qpPmBatchFresh q e)) ∗
        "%Hj" ∷ ⌜j ≤ ks.length⌝ ∗
        "%Hn" ∷ ⌜qpPmPropSize rc < 2 ^ 63 →
          sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize (rc.batches.take j) : Nat)⌝ : IProp GF) $$ [i n e HS]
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
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ a b => qpPmBatchRoC (GF := GF) a b) hp hen $$ Hks
      wp_apply (wp_load_slice_index (V := Loc) ss (sint.Z (W64 (j : Int))) ps ds p h0) $$ [HS] as HS
      · iframe; ipureintro; rw [hsj]; exact hp
      try wp_auto
      first
        | (ihave #Hxg := qpPmPropSubFresh_kv ps _ j p en hp hen _ $$ Hsf
           ihave #Hxf := guardF_ite _ (qpPmBatchSize en) (qpPmBatchFresh p en) $$ Hxg)
        | (ihave #Hsf' := Hsf
           iunfold qpPmPropSubFresh at Hsf'
           icases Hsf' with #H
           ihave #Hxg := (BigSepL2.bigSepL2_lookup (Φ := fun _ a b => guardF (qpPmBatchSize b) (qpPmBatchFresh (GF := GF) a b)) hp hen) $$ H
           ihave #Hxt := qpPmProp_iteT _ $$ Hxg
           ihave #Hxf := guardF_ite true (qpPmBatchSize en) (qpPmBatchFresh p en) $$ Hxt)
        | ihave #Hxf := qpPmProp_iteF (qpPmBatchFresh (GF := GF) p en)
      first
        | wp_apply (wp_SlotSize p en true (true && decide (qpPmBatchSize en < 2 ^ 63)) (fun h h' => guardFr h h')) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
        | wp_apply (wp_SlotSize p en false false (fun h => by cases h)) $$ [$Hpkg $Hx $Hxf] as %kw ⟨%Hkw, Hkwf⟩
      try wp_auto
      wp_apply wp_SizeVarint
      try wp_auto
      wp_for_post
      iframe
      iexists (j + 1), _, p
      rw [hw]
      iframe
      have hen' : rc.batches[j]? = some en := by subst hrc; exact hen
      have hkb : qpPmPropSize rc < 2 ^ 63 → qpPmBatchSize en < 2 ^ 63 := by
        intro hb
        have := qpPmBatchRecSize_of_mem_le rc.batches j en hen'
        rw [qpPmPropSize_eq] at hb
        unfold qpPmBatchRecSize at this; omega
      isplitl [Hacc Hkwf]
      · iapply (qpPmBatchFresh_acc_step ps ks j p en _ hp hen) $$ Hacc
        iintro %h
        first
          | (iapply guardF_intro; iintro %h1; iapply Hkwf; ipureintro; first | exact h1 | exact ⟨rfl, h1⟩)
          | iexact Hxg
      ipureintro
      refine ⟨hj, ?_⟩
      exact qpPmProp_loopStep rc j en hen' nv kw Hn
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
      have hrk : rc.batches = ks := by subst hrc; rfl
      rw [hrk, List.take_length] at Hn
      have hul : uint.nat us.len = u.length := models_lab.pbcodec.uintOfSint _ _ Hul
      have hul' : uint.nat us.len = rc.uf.length := by subst hrc; exact hul
      have Hn' : qpPmPropSize rc < 2 ^ 63 → sint.Z nv = (qpPmPropPre rc + qpPmBatchRepSize rc.batches : Nat) := by
        rw [hrk]; exact Hn
      have key := qpPmProp_loopEnd rc nv us.len hul' Hn'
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
        isplitl [state Priority ProposerId ThreadId Ids ClientBatches unknownFields sizeCache HUs HS HB1]
        · unfold qpPmPropOwnP
          iexists (raxos.replica.src.ProposerMessage_Proposal.mk st _ us _ _ _ _ _)
          isplitl [state Priority ProposerId ThreadId Ids ClientBatches unknownFields sizeCache]
          · iapply typedPointsto_combine _ _ _ Hl0
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitr
          · ipureintro; exact ⟨rfl, rfl, Huf⟩
          isplitr
          · ipureintro; exact ⟨rfl, rfl, rfl⟩
          isplitl [HB1]
          · iexists d1; iexact HB1
          try iframe #
          isplitl [HS]
          · iexists ds; iexact HS
          iexists du; iexact HUs
        isplitr
        · ipureintro
          intro hsz
          exact ⟨key hsz, cacheStore_of_sum M _ _
            (by first | exact Or.inl ⟨rfl, Hif⟩ | exact Or.inr ⟨rfl, Hif⟩) (key hsz)⟩
        · first
            | iexact Hsf
            | (unfold qpPmPropSubFresh
               iapply Hacc
               ipureintro; first | rfl | trivial)

end proof

end EtcdGrove
end Perennial
