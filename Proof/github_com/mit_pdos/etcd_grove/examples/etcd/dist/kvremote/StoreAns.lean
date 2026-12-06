/-
Lean-first (no Rocq counterpart).

# kvremote's far-side store: its base store and its answers (kv scw, #84, 2026-12-06)

The pure part of kvremote's store (`Store.lean`) over txnwork's model (`ModelLemmas.lean`,
`Steps.lean`):

- **The outputs** `VOut`: a model output that is not a failed call's (`err` false) and whose
  encoding fits a slice (`outputBytes` shorter than `2 ^ 63`): only such outputs can be told apart
  by their bytes (`remote.Run.spec`'s `hinj`; no injection of all outputs into lists of bounded
  length exists).
- **The base store** `kvB`: txnwork's `TS` (its state steps by `mrunL`), its output read as a
  `VOut` (`kvOut`; never looked at: the answers are `kvAns`'s), and a **read** what the model
  treats as one (`isWriteL` false) of the workload's size (`WorkIn`) and of a kind the model
  runs as a read: a range, or a transaction with no write (`isWriteK`). On an input `Gen` returns
  it is `isWriteL` (`isWriteK_gen`); an input of another kind (`4` or above) is run by `mrun` as a
  transaction, which may write although `isWrite` says it does not (the workload's model and
  `isWrite` disagree there; `Gen` never returns one), so it is a write here, and a read leaves the
  state unchanged (`kvB_reads_stay`, from `runTxL_read`).
- **A good state** `kvGood`: sorted by key, its keys the workload's (`GoodSt`), its values at most
  `valMax` bytes.
- **The answers** `kvAns x st o`: `outEqualL` accepts `o` against the model's output at `st` (what
  `TStep.ok` takes): a range's key-values sorted by a target other than the key may come in any
  order among ties (`rangeMatchL`). **A read has an answer at every good state** (`kvAns_read`):
  the model's output with each range's key-values cut to the limit (`ansW`; the model's own
  output keeps them all), whose bytes fit a slice (`outputBytes_ansW_lt`: at most `sizeIn x < 2^32`
  results of at most `1024` key-values each, `runTxL_top_res_le_size`, `kvs_length_le_wks`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CloLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin
open Classical

section pure
variable [GooseExts]

/-! ## Sorting keeps the key-values -/

theorem mergeL_perm' (t o : w64) : ∀ (xs ys : List KV), (mergeL t o xs ys).Perm (xs ++ ys)
  | [], ys => by rw [mergeL_nil_left]; rfl
  | x :: xs, [] => by rw [mergeL_nil_right, List.append_nil]
  | x :: xs, y :: ys => by
    rw [mergeL_cons]
    by_cases hc : (if o = W64 2 then (tgtCmpL y x t).swap else tgtCmpL y x t) = .lt
    · rw [if_pos hc]
      exact ((mergeL_perm' t o (x :: xs) ys).cons y).trans (List.perm_middle (l₁ := x :: xs)).symm
    · rw [if_neg hc]
      exact (mergeL_perm' t o xs (y :: ys)).cons x
termination_by xs ys => xs.length + ys.length

theorem sortKVsL_perm' (t o : w64) (kvs : List KV) : (sortKVsL kvs t o).Perm kvs := by
  by_cases h : kvs.length ≤ 1
  · rw [sortKVsL_short kvs t o h]
  · rw [sortKVsL_long kvs t o h]
    have h1 := sortKVsL_perm' t o (kvs.take (kvs.length / 2))
    have h2 := sortKVsL_perm' t o (kvs.drop (kvs.length / 2))
    refine (mergeL_perm' t o _ _).trans ((h1.append h2).trans ?_)
    rw [List.take_append_drop]
termination_by kvs.length
decreasing_by all_goals (simp only [List.length_take, List.length_drop]; omega)

/-! ## A range's key-values -/

/-- The most bytes of a value the far side's store holds. -/
abbrev valMax : Nat := 2 ^ 20

/-- **A good state** (see the file header). -/
def kvGood (st : GSt) : Prop := GoodSt st ∧ ∀ e ∈ st.kvs, e.r'.Val'.length ≤ valMax

/-- A key-value of a store `es`: an entry's key, with at most its value's bytes. -/
def KVOf (es : List entry) (kv : KV) : Prop :=
  ∃ e ∈ es, kv.Key' = e.key' ∧ kv.R'.Val'.length ≤ e.r'.Val'.length

theorem sortIf_perm (c : Prop) [Decidable c] (l : List KV) (t o : w64) :
    (if c then sortKVsL l t o else l).Perm l := by
  split
  · exact sortKVsL_perm' _ _ _
  · exact List.Perm.refl _

theorem rangeAllL_of (es : List entry) (key e : GoString) (o : ROpt) :
    (((rangeAllL es key e o).1.map KV.Key').Perm
      ((es.filter (fun x => inRangeL x.key' key e)).map entry.key')) ∧
    ∀ kv ∈ (rangeAllL es key e o).1, KVOf es kv := by
  have hl0 : ((es.filter (fun x => inRangeL x.key' key e)).map
      (fun x => (⟨x.key', x.r'⟩ : KV))).map KV.Key' =
      (es.filter (fun x => inRangeL x.key' key e)).map entry.key' := by
    simp [List.map_map, Function.comp_def]
  have hm0 : ∀ kv ∈ (es.filter (fun x => inRangeL x.key' key e)).map
      (fun x => (⟨x.key', x.r'⟩ : KV)), KVOf es kv := by
    intro kv hkv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hkv
    exact ⟨x, (List.mem_filter.1 hx).1, rfl, Nat.le_refl _⟩
  have hp1 := sortIf_perm (effOrderL o ≠ W64 0) ((es.filter (fun x => inRangeL x.key' key e)).map
      (fun x => (⟨x.key', x.r'⟩ : KV))) o.Target' (effOrderL o)
  unfold rangeAllL
  dsimp only
  split
  · refine ⟨?_, ?_⟩
    · rw [List.map_map]
      have : (KV.Key' ∘ fun kv : KV => (⟨kv.Key', { kv.R' with Val' := [] }⟩ : KV)) = KV.Key' := rfl
      rw [this, ← hl0]; exact hp1.map _
    · intro kv hkv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hkv
      obtain ⟨en, hen, hk, _⟩ := hm0 y (hp1.subset hy)
      exact ⟨en, hen, hk, by simp⟩
  · exact ⟨hl0 ▸ hp1.map _, fun kv h => hm0 kv (hp1.subset h)⟩

/-- A range's key-values have distinct keys, and are at most the store's, on a sorted store. -/
theorem rangeAllL_nodup (es : List entry) (hs : KeysSorted es) (key e : GoString) (o : ROpt) :
    ((rangeAllL es key e o).1.map KV.Key').Nodup ∧ (rangeAllL es key e o).1.length ≤ es.length := by
  obtain ⟨hp, -⟩ := rangeAllL_of es key e o
  have hnd : (es.map entry.key').Nodup := by
    unfold KeysSorted at hs
    rw [List.Nodup, List.pairwise_map]
    exact hs.imp (fun {a b} (h : go.GoStringLt a.key' b.key') (he : a.key' = b.key') =>
      go.goStringLt_irrefl _ (he ▸ h))
  have hsub : ((es.filter (fun x => inRangeL x.key' key e)).map entry.key').Sublist (es.map entry.key') :=
    List.filter_sublist.map _
  refine ⟨hp.nodup_iff.2 (hnd.sublist hsub), ?_⟩
  have h1 := hp.length_eq
  simp only [List.length_map] at h1
  rw [h1]
  exact List.length_filter_le _ _

/-! ## The witness's ranges: cut to the limit -/

/-- `rangeMatchL`'s number of key-values: the limit, if below the count. -/
def limN (o : ROpt) (all : List KV) : Nat :=
  if 0 < sint.Z o.Limit' ∧ sint.Z o.Limit' < all.length then (sint.Z o.Limit').toNat else all.length

theorem limN_le (o : ROpt) (all : List KV) : limN o all ≤ all.length := by
  unfold limN; split <;> omega

theorem tgtCmpL_self (a : KV) (t : w64) : tgtCmpL a a t = .eq := by
  unfold tgtCmpL
  split
  · exact Std.ReflCmp.compare_self (cmp := cmpW)
  split
  · exact Std.ReflCmp.compare_self (cmp := cmpW)
  split
  · exact Std.ReflCmp.compare_self (cmp := cmpW)
  split
  · exact Std.ReflCmp.compare_self (cmp := cmpS)
  · exact Std.ReflCmp.compare_self (cmp := cmpS)

/-- **A range's key-values cut to the limit match the model's**, when the keys are distinct. -/
theorem rangeMatchL_take (o : ROpt) (all : List KV) (c : w64) (m : Bool)
    (hnd : (all.map KV.Key').Nodup) : rangeMatchL o (all.take (limN o all)) c m all c m = true := by
  have hle := limN_le o all
  have hget : ∀ i < limN o all, (all.take (limN o all)).getD i ⟨[], zVR⟩ = all.getD i ⟨[], zVR⟩ := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  unfold rangeMatchL
  simp only [decide_eq_true_eq, List.length_take, true_and]
  refine ⟨by unfold limN at hle ⊢; omega, ?_⟩
  intro i hi
  have hi' : i < limN o all := by omega
  rw [hget i hi']
  refine ⟨tgtCmpL_self _ _, ?_⟩
  split
  · rfl
  · have hia : i < all.length := by omega
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia]
      exact List.getElem_mem hia
    · intro j hj
      rw [hget j (by omega)]
      have hja : j < all.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hia]
      simp only [Option.getD_some]
      intro he
      have := (List.pairwise_iff_getElem.1 hnd) j i (by simpa using hja) (by simpa using hia) hj
      simp only [List.getElem_map] at this
      exact this he

/-- A result cut to its operation's limit (a range's; the others as they are). -/
def truncR (op : TOp) (r : TResM) : TResM :=
  if r.kind = W64 0 then { r with kvs := r.kvs.take (limN op.Opt' r.kvs) } else r

/-- A result whose key-values (if any) are a range's of the store `es`. -/
def ResOk (es : List entry) (r : TResM) : Prop :=
  r.kvs = [] ∨ ∃ key e o, r.kvs = (rangeAllL es key e o).1

theorem resEqualL_truncR (es : List entry) (hs : KeysSorted es) (op : TOp) (r : TResM)
    (hr : ResOk es r) : resEqualL op (truncR op r) r = true := by
  have hnd : (r.kvs.map KV.Key').Nodup := by
    rcases hr with h | ⟨key, e, o, h⟩
    · rw [h]; exact List.nodup_nil
    · rw [h]; exact (rangeAllL_nodup es hs key e o).1
  unfold truncR resEqualL
  by_cases hk : r.kind = W64 0
  · simp only [hk, ↓reduceIte, ne_eq, not_true_eq_false]
    have h02 : ¬ (W64 0 = W64 2) := by decide
    simp only [h02, ↓reduceIte]
    exact rangeMatchL_take _ _ _ _ hnd
  · simp only [hk, ↓reduceIte, ne_eq, not_true_eq_false]
    by_cases h2 : r.kind = W64 2 <;> by_cases h3 : r.kind = W64 3 <;> simp [h2, h3, hk]

/-! ## A read leaves the store -/

/-- **A transaction with no write runs on the store unchanged**: its store, no change, its
results' operations as many as its results, every result's key-values a range's of the store. -/
theorem runTxL_read (x : InM) (pre : List entry) (r : w64) :
    ∀ (t : TxM) (kvs : List entry), txWritesL x t = false →
      (runTxL x pre kvs r t).1 = kvs ∧ (runTxL x pre kvs r t).2.2.2.1 = false ∧
      (runTxL x pre kvs r t).2.2.1.length = (runTxL x pre kvs r t).2.1.length ∧
      ∀ q ∈ (runTxL x pre kvs r t).2.1, ResOk kvs q := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro kvs hw
  rw [txWritesL_unfold, List.any_eq_false] at hw
  rw [runTxL_unfold]
  simp only
  apply foldl_inv (fun b : RunAcc => b.1 = kvs ∧ b.2.2.2 = false ∧ b.2.2.1.length = b.2.1.length ∧
    ∀ q ∈ b.2.1, ResOk kvs q)
  · exact ⟨rfl, rfl, rfl, fun _ h => by cases h⟩
  intro b op hmem ⟨hb1, hb2, hb3, hb4⟩
  have hop : op ∈ t.thn ++ t.els := by
    split at hmem
    · exact List.mem_append_left _ hmem
    · exact List.mem_append_right _ hmem
  have hw' := hw op hop
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and] at hw'
  obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hw'
  unfold runStepL
  rw [if_neg hk1, if_neg hk2]
  split
  · refine ⟨hb1, hb2, by simp [hb3], ?_⟩
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hb4 q hq
    · simp only [List.mem_singleton] at hq
      subst hq
      exact Or.inr ⟨op.Key', op.End', op.Opt', by rw [hb1]⟩
  split
  · rename_i h3
    have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    have hnw : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub')) = false := by
      cases h : txWritesL x (nodeTxL x t.idx (sint.Z op.Sub'))
      · rfl
      · exact absurd h (hk3 h3)
    obtain ⟨i1, i2, i3, i4⟩ := IH _ hlt _ rfl b.1 hnw
    refine ⟨i1.trans hb1, by rw [hb2, i2], by simp [hb3, i3], ?_⟩
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hb4 q hq
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl rfl
      · have := i4 q hq; rw [hb1] at this; exact this
  · exact ⟨hb1, hb2, hb3, hb4⟩

/-- **The model's reads** (see the file header). -/
def isWriteK (x : InM) : Bool :=
  !(decide (WorkIn x) &&
    (decide (x.kind = W64 0) || (decide (x.kind = W64 3) && !txWritesL x (topTxL x))))

theorem kind_cases (x : InM) (h : 0 ≤ sint.Z x.kind ∧ sint.Z x.kind < 4) :
    x.kind = W64 0 ∨ x.kind = W64 1 ∨ x.kind = W64 2 ∨ x.kind = W64 3 := by
  have : sint.Z x.kind = 0 ∨ sint.Z x.kind = 1 ∨ sint.Z x.kind = 2 ∨ sint.Z x.kind = 3 := by omega
  rcases this with h | h | h | h
  · left; word
  · right; left; word
  · right; right; left; word
  · right; right; right; word

/-- On an input `Gen` returns, the model's reads are `isWriteL`'s. -/
theorem isWriteK_gen (x : InM) (hg : GenIn x) : isWriteK x = isWriteL x := by
  obtain ⟨⟨h0, h4, -, -, -, hw, -⟩, -⟩ := hg
  have h01 : ¬ (W64 0 = W64 1) := by decide
  have h02 : ¬ (W64 0 = W64 2) := by decide
  have h03 : ¬ (W64 0 = W64 3) := by decide
  have h12 : ¬ (W64 1 = W64 2) := by decide
  have h13 : ¬ (W64 1 = W64 3) := by decide
  have h23 : ¬ (W64 2 = W64 3) := by decide
  unfold isWriteK isWriteL
  rcases kind_cases x ⟨h0, h4⟩ with h | h | h | h <;> rw [h] <;>
    simp [hw, h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12,
      Ne.symm h13, Ne.symm h23]

/-- **A read leaves the state**: a range, or a transaction with no write. -/
theorem mrunL_read (x : InM) (st : GSt) (h : isWriteK x = false) : (mrunL x st).1 = st := by
  unfold isWriteK at h
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨-, h | ⟨h3, hw⟩⟩ := h
  · unfold mrunL; rw [if_pos h]
  · have h0 : ¬ x.kind = W64 0 := by rw [h3]; decide
    have h1 : ¬ x.kind = W64 1 := by rw [h3]; decide
    have h2 : ¬ x.kind = W64 2 := by rw [h3]; decide
    obtain ⟨r1, r2, -, -⟩ := runTxL_read x st.kvs (st.rev + W64 1) (topTxL x) st.kvs hw
    unfold mrunL
    rw [if_neg h0, if_neg h1, if_neg h2]
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · rw [r1, r2]; rfl

/-! ## The base store -/

/-- **An output** (see the file header). -/
abbrev VOut := {o : OutM // o.err = false ∧ (outputBytes o).length < 2 ^ 63}

/-- The zero output, as a `VOut`. -/
def zVOut : VOut := ⟨zOut, rfl, by simp [zOut, outputBytes, kvsBytes, encU64_length, encBool]⟩

/-- A model output as a `VOut`, when it is one (else the zero output). -/
def kvOut (o : OutM) : VOut :=
  if h : o.err = false ∧ (outputBytes o).length < 2 ^ 63 then ⟨o, h⟩ else zVOut

/-- **The base store** (see the file header): `TS`, its reads `isWriteK`'s. -/
def kvB : linkv.PendSpec GSt InM VOut where
  init := gSt0
  step x st := ((mrunL x st).1, kvOut (mrunL x st).2.1)
  isWrite := isWriteK

theorem kvB_reads_stay (x : InM) (st : GSt) (h : kvB.isWrite x = false) : (kvB.step x st).1 = st :=
  mrunL_read x st h

/-- `kvB` steps the state as `TS` (their silent steps are the same). -/
theorem kvB_step_fst (x : InM) (st : GSt) : (kvB.step x st).1 = (TS.step x st).1 := rfl

theorem reach_kvB {c c' : linkv.PCfg GSt InM} (h : linkv.PReach kvB c c') : linkv.PReach TS c c' := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih =>
    refine .step ?_ ih
    cases hs with
    | apply i hm => exact .apply _ i hm
    | perm p hp => exact .perm _ p hp

theorem closed_kvB {S : linkv.PSet GSt InM} (h : linkv.PSet.Closed TS S) : linkv.PSet.Closed kvB S :=
  fun c c' hc hr => h c c' hc (reach_kvB hr)

/-! ## The answers -/

/-- **The answers** (see the file header). -/
def kvAns (x : InM) (st : GSt) (o : VOut) : Prop :=
  outEqualL x (mrunL x st).2.2 o.1 (mrunL x st).2.1 = true

/-- An output with each range's key-values cut to its limit (`ops`: the operations of its
results). -/
def cutOut (x : InM) (ops : List TOp) (m : OutM) : OutM :=
  { m with kvs := m.kvs.take (limN x.opt m.kvs), res := List.zipWith truncR ops m.res }

/-- **The witness**: the model's output, each range's key-values cut to its limit. -/
def ansW (x : InM) (st : GSt) : OutM := cutOut x (mrunL x st).2.2 (mrunL x st).2.1

theorem getD_zipWith_truncR (ops : List TOp) (res : List TResM) (i : Nat) (hi : i < res.length)
    (hl : ops.length = res.length) :
    (List.zipWith truncR ops res).getD i (zRes (W64 0)) =
      truncR (ops.getD i zTOp) (res.getD i (zRes (W64 0))) := by
  have ho : i < ops.length := by omega
  have hz : i < (List.zipWith truncR ops res).length := by simp; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz, Option.getD_some,
    List.getElem_zipWith, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

/-- **The cut output is an answer `outEqualL` accepts**: a refusal; a range on a sorted store;
a transaction whose results are ranges of a sorted store, as many as their operations. -/
theorem outEqualL_cutOut (x : InM) (ops : List TOp) (m : OutM) (es : List entry)
    (hs : KeysSorted es) (hm : m.err = false)
    (h : m.fail ≠ W64 0 ∨ (x.kind = W64 0 ∧ (m.kvs.map KV.Key').Nodup) ∨
      (x.kind ≠ W64 0 ∧ x.kind ≠ W64 1 ∧ x.kind ≠ W64 2 ∧ ops.length = m.res.length ∧
        ∀ q ∈ m.res, ResOk es q)) :
    outEqualL x ops (cutOut x ops m) m = true := by
  unfold outEqualL cutOut
  dsimp only
  simp only [hm, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, false_or, ↓reduceIte]
  by_cases hf : m.fail = W64 0
  · simp only [hf, not_true_eq_false, ↓reduceIte]
    rcases h with h | ⟨hk, hnd⟩ | ⟨h0, h1, h2, hl, hr⟩
    · exact absurd hf h
    · simp only [hk, ↓reduceIte]
      exact rangeMatchL_take _ _ _ _ hnd
    · simp only [h0, h1, h2, ↓reduceIte, List.length_zipWith, hl, Nat.min_self, decide_eq_true_eq,
        true_and]
      intro i hi
      rw [getD_zipWith_truncR ops m.res i hi hl]
      exact resEqualL_truncR es hs _ _ (hr _ (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi))
  · rw [if_pos hf]

/-- **What `mrun` answers to a read**: no failed call; a refusal, a range (on a sorted store, its
key-values with distinct keys), or a transaction whose results are ranges of the store, as many as
their operations, at most `sizeIn x`. -/
theorem mrunL_readOut (x : InM) (st : GSt) (hs : KeysSorted st.kvs) (h : isWriteK x = false) :
    (mrunL x st).2.1.err = false ∧
    ((mrunL x st).2.1.fail ≠ W64 0 ∨
      (x.kind = W64 0 ∧ ((mrunL x st).2.1.kvs.map KV.Key').Nodup) ∨
      (x.kind ≠ W64 0 ∧ x.kind ≠ W64 1 ∧ x.kind ≠ W64 2 ∧
        (mrunL x st).2.2.length = (mrunL x st).2.1.res.length ∧
        ∀ q ∈ (mrunL x st).2.1.res, ResOk st.kvs q)) ∧
    ((mrunL x st).2.1.kvs = [] ∨ ∃ key e o, (mrunL x st).2.1.kvs = (rangeAllL st.kvs key e o).1) ∧
    (∀ q ∈ (mrunL x st).2.1.res, ResOk st.kvs q) ∧ (mrunL x st).2.1.res.length ≤ sizeIn x := by
  unfold isWriteK at h
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨hw, h | ⟨h3, hnw⟩⟩ := h
  · unfold mrunL
    rw [if_pos h]
    refine ⟨rfl, Or.inr (Or.inl ⟨h, (rangeAllL_nodup _ hs _ _ _).1⟩),
      Or.inr ⟨_, _, _, rfl⟩, fun q hq => by simp [zOut] at hq, by simp [zOut]⟩
  · have h0 : ¬ x.kind = W64 0 := by rw [h3]; decide
    have h1 : ¬ x.kind = W64 1 := by rw [h3]; decide
    have h2 : ¬ x.kind = W64 2 := by rw [h3]; decide
    have h1' : ¬ W64 1 = W64 0 := by decide
    have h2' : ¬ W64 2 = W64 0 := by decide
    have h3' : ¬ W64 3 = W64 0 := by decide
    obtain ⟨-, -, r3, r4⟩ := runTxL_read x st.kvs (st.rev + W64 1) (topTxL x) st.kvs hnw
    have r5 := runTxL_top_res_le_size x hw st.kvs st.kvs (st.rev + W64 1)
    unfold mrunL
    simp only [h0, h1, h2, ↓reduceIte]
    split
    · exact ⟨rfl, Or.inl (by simp [zOut] <;> exact h3'), Or.inl rfl, fun q hq => by simp [zOut] at hq,
        by simp [zOut]⟩
    split
    · exact ⟨rfl, Or.inl (by simp [zOut] <;> exact h2'), Or.inl rfl, fun q hq => by simp [zOut] at hq,
        by simp [zOut]⟩
    split
    · exact ⟨rfl, Or.inl (by simp [zOut] <;> exact h1'), Or.inl rfl, fun q hq => by simp [zOut] at hq,
        by simp [zOut]⟩
    · exact ⟨rfl, Or.inr (Or.inr ⟨h0, h1, h2, r3, r4⟩), Or.inl rfl, r4, r5⟩

/-! ## The witness's bytes -/

/-- A key-value's bytes, of a good store's key-value. -/
theorem kvBytes_le (es : List entry) (hk : ∀ e ∈ es, e.key' ∈ wksL ∧ e.r'.Val'.length ≤ valMax)
    (kv : KV) (h : KVOf es kv) : (kvBytes kv).length ≤ 45 + valMax := by
  obtain ⟨e, he, hkey, hv⟩ := h
  obtain ⟨hw, hval⟩ := hk e he
  have h5 : e.key'.length = 5 := by
    obtain ⟨n, -, hn⟩ := List.mem_map.1 hw
    rw [← hn]; rfl
  simp only [kvBytes, vrBytes, encStr, List.length_append, encU64_length]
  rw [hkey, h5]
  omega

theorem flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [Nat.succ_mul]; omega

/-- A list of at most `1024` of a good store's key-values. -/
theorem kvsBytes_le (es : List entry) (hk : ∀ e ∈ es, e.key' ∈ wksL ∧ e.r'.Val'.length ≤ valMax)
    (l : List KV) (hl : l.length ≤ 1024) (h : ∀ kv ∈ l, KVOf es kv) :
    (kvsBytes l).length ≤ 8 + 1024 * (45 + valMax) := by
  have := flatMap_length_le l kvBytes (45 + valMax) (fun kv hkv => kvBytes_le es hk kv (h kv hkv))
  simp only [kvsBytes, List.length_append, encU64_length]
  have : l.length * (45 + valMax) ≤ 1024 * (45 + valMax) := Nat.mul_le_mul_right _ hl
  omega

/-- A range's key-values (or none), cut to any length, of a good store. -/
theorem kvs_ok (es : List entry) (hs : KeysSorted es)
    (hk : ∀ e ∈ es, e.key' ∈ wksL ∧ e.r'.Val'.length ≤ valMax) (l : List KV)
    (h : l = [] ∨ ∃ key e o, l = (rangeAllL es key e o).1) (n : Nat) :
    (l.take n).length ≤ 1024 ∧ ∀ kv ∈ l.take n, KVOf es kv := by
  have hes : es.length ≤ 1024 := kvs_length_le_wks es hs (fun e he => (hk e he).1)
  rcases h with rfl | ⟨key, e, o, rfl⟩
  · simp
  · refine ⟨?_, fun kv hkv => (rangeAllL_of es key e o).2 kv (List.mem_of_mem_take hkv)⟩
    have := (rangeAllL_nodup es hs key e o).2
    simp only [List.length_take]; omega

/-- **The cut output's bytes fit a slice**: at most `2 ^ 32` results, each of at most `1024` of a
good store's key-values. -/
theorem outputBytes_cutOut_lt (x : InM) (ops : List TOp) (m : OutM) (es : List entry)
    (hs : KeysSorted es) (hk : ∀ e ∈ es, e.key' ∈ wksL ∧ e.r'.Val'.length ≤ valMax)
    (hkv : m.kvs = [] ∨ ∃ key e o, m.kvs = (rangeAllL es key e o).1)
    (hres : ∀ q ∈ m.res, ResOk es q) (hrl : m.res.length < 2 ^ 32) :
    (outputBytes (cutOut x ops m)).length < 2 ^ 63 := by
  have hK := kvs_ok es hs hk m.kvs hkv (limN x.opt m.kvs)
  have hkb := kvsBytes_le es hk _ hK.1 hK.2
  have hr : ∀ r ∈ List.zipWith truncR ops m.res, (tResBytes r).length ≤ 26 + (8 + 1024 * (45 + valMax)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi1 : i < m.res.length := by simp at hi; omega
    have hi2 : i < ops.length := by simp at hi; omega
    rw [List.getElem_zipWith]
    have hq := hres _ (List.getElem_mem hi1)
    have hv : valMax = 1048576 := rfl
    unfold truncR
    split
    · have hK' := kvs_ok es hs hk _ hq (limN (ops[i]'hi2).Opt' (m.res[i]'hi1).kvs)
      have := kvsBytes_le es hk _ hK'.1 hK'.2
      simp only [tResBytes, List.length_append, encU64_length, encBool, List.length_singleton]
      omega
    · have hK' := kvs_ok es hs hk _ hq (m.res[i]'hi1).kvs.length
      rw [List.take_length] at hK'
      have := kvsBytes_le es hk _ hK'.1 hK'.2
      simp only [tResBytes, List.length_append, encU64_length, encBool, List.length_singleton]
      omega
  have hfl := flatMap_length_le _ tResBytes _ hr
  have hzl : (List.zipWith truncR ops m.res).length ≤ 2 ^ 32 - 1 := by
    simp only [List.length_zipWith]; omega
  have : (List.zipWith truncR ops m.res).length * (26 + (8 + 1024 * (45 + valMax))) ≤
      (2 ^ 32 - 1) * (26 + (8 + 1024 * (45 + valMax))) := Nat.mul_le_mul_right _ hzl
  have hv : valMax = 1048576 := rfl
  unfold cutOut
  simp only [outputBytes, List.length_append, encU64_length, encBool, List.length_singleton]
  omega

/-! ## A read has an answer -/

/-- **A read has an answer at every good state** (see the file header). -/
theorem kvAns_read (x : InM) (st : GSt) (hg : kvGood st) (h : kvB.isWrite x = false) :
    ∃ o, kvAns x st o := by
  obtain ⟨⟨hs, hkeys⟩, hvals⟩ := hg
  have hk : ∀ e ∈ st.kvs, e.key' ∈ wksL ∧ e.r'.Val'.length ≤ valMax :=
    fun e he => ⟨hkeys e he, hvals e he⟩
  have hw : WorkIn x := by
    unfold kvB isWriteK at h
    simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  obtain ⟨herr, hcase, hkv, hres, hrl⟩ := mrunL_readOut x st hs h
  have hlt : (mrunL x st).2.1.res.length < 2 ^ 32 := Nat.lt_of_le_of_lt hrl hw.2.1
  refine ⟨⟨ansW x st, herr, outputBytes_cutOut_lt x _ _ st.kvs hs hk hkv hres hlt⟩, ?_⟩
  exact outEqualL_cutOut x _ _ st.kvs hs herr hcase

/-! ## A step keeps a store good -/

/-- Values at most `N` bytes. -/
def ValsLe (N : Nat) (es : List entry) : Prop := ∀ e ∈ es, e.r'.Val'.length ≤ N

theorem valsLe_setKey {N : Nat} {es : List entry} (h : ValsLe N es) (k : GoString) (r : VR)
    (hr : r.Val'.length ≤ N) : ValsLe N (setKeyL es k r) := by
  intro e he
  unfold setKeyL at he
  simp only [List.mem_append, List.mem_cons] at he
  rcases he with he | rfl | he
  · exact h e (List.mem_of_mem_take he)
  · exact hr
  · exact h e (List.mem_of_mem_drop he)

theorem lookupL_val_le {N : Nat} {es : List entry} (h : ValsLe N es) (k : GoString) :
    (lookupL es k).1.Val'.length ≤ N := by
  unfold lookupL
  split
  · rename_i e he
    split
    · exact h e (List.mem_of_getElem? he)
    · simp [zVR]
  · simp [zVR]

theorem valsLe_putIgn {N : Nat} {es : List entry} (h : ValsLe N es) (r : w64) (k v : GoString)
    (ign : w64) (hv : v.length ≤ N) : ValsLe N (putIgnL es r k v ign) := by
  unfold putIgnL putL
  split
  · exact valsLe_setKey h _ _ (lookupL_val_le h k)
  · exact valsLe_setKey h _ _ hv

theorem valsLe_delRange {N : Nat} {es : List entry} (h : ValsLe N es) (key e : GoString) :
    ValsLe N (delRangeL es key e).1 := fun x hx => h x (List.mem_filter.1 hx).1

/-- A value `Gen` puts: at most two bytes. -/
theorem ignVal_le {ign : w64} {v : GoString} (h : ignValOkG ign v) : v.length ≤ 2 := by
  obtain ⟨-, -, h⟩ := h
  split at h
  · rw [h]; simp
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h; simp [valNameL]

/-- A run of a transaction whose puts are of short values keeps the values short. -/
theorem runTxL_vals (x : InM) (pre : List entry) (r : w64) (N : Nat)
    (hops : ∀ op ∈ allOps x, op.Kind' = W64 1 → op.Val'.length ≤ N) :
    ∀ (t : TxM), TxOps x t → ∀ (kvs : List entry), ValsLe N kvs →
      ValsLe N (runTxL x pre kvs r t).1 := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro ht kvs hk
  rw [runTxL_unfold]
  dsimp only
  apply foldl_inv (fun b : RunAcc => ValsLe N b.1)
  · exact hk
  intro b op hmem hb
  have hop : op ∈ allOps x := ht op (by split at hmem <;> simp [hmem])
  unfold runStepL
  split
  · rename_i h1
    exact valsLe_putIgn hb _ _ _ _ (hops op hop h1)
  split
  · exact valsLe_delRange hb _ _
  split
  · exact hb
  split
  · have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    exact IH _ hlt _ rfl (txOps_node x _ _) b.1 hb
  · exact hb

/-- **A step of an input `Gen` returns keeps a store good** (the far side's `kvGood`). -/
theorem mrunL_kvGood (x : InM) (hx : GenIn x) (st : GSt) (hg : kvGood st) :
    kvGood (mrunL x st).1 := by
  obtain ⟨⟨h0, h4, -, h1, -, hw, h3⟩, -⟩ := hx
  refine ⟨mrunL_good x hw st hg.1, ?_⟩
  have hv : ValsLe valMax st.kvs := hg.2
  show ValsLe valMax (mrunL x st).1.kvs
  unfold mrunL
  rcases kind_cases x ⟨h0, h4⟩ with hk | hk | hk | hk
  · rw [if_pos hk]; exact hv
  · rw [if_neg (by rw [hk]; decide), if_pos hk]
    split
    · exact hv
    · exact valsLe_putIgn hv _ _ _ _ (Nat.le_trans (ignVal_le (h1 hk).2) (by decide))
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk]
    dsimp only
    split
    · exact valsLe_delRange hv _ _
    · exact hv
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    dsimp only
    split
    · exact hv
    split
    · exact hv
    split
    · exact hv
    · obtain ⟨-, -, -, -, -, hops, -⟩ := h3 hk
      refine runTxL_vals x st.kvs _ valMax ?_ (topTxL x) (txOps_top x) st.kvs hv
      intro op hop hk1
      have := (hops op (by simpa [allOps, nodeOps] using hop)).2.2.2.1 hk1
      exact Nat.le_trans (ignVal_le this.2) (by decide)

end pure

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
