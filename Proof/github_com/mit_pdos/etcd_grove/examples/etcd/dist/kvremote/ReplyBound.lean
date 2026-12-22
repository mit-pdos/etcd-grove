/-
Lean-first (no Rocq counterpart).

# kvremote: a client machine's reply fits a slice (kvscw-tw22, #84, 2026-12-06)

A client machine answers the orchestrator with the output `call` returned (`Node`), which is a store
output `VOut` only if its encoding fits a slice (`outputBytes` shorter than `2 ^ 63`). `call`'s spec gives
an answer the model allows at the state its update fired at (`outOkAt`, `outEqualL` against `mrunL`'s) with
the shape its Go literals build (`outShape`); at a good state of the far side (`kvGood`: keys the
workload's, values at most `valMax` bytes) that bounds it (`outBytes_lt`):

- the model's own output has at most `1024` key-values of at most `45 + valMax` bytes each, in its range
  output and in every range result of a transaction (`mrunL_small`: a transaction's stores stay good,
  `runTxL_small`), and at most `sizeIn x < 2 ^ 32` results;
- an answer `outEqualL` accepts has, for a range (or a range result), at most as many key-values as the
  model's, each one of the model's (`rangeMatchL_small`), and the shape gives the rest: no key-values
  outside ranges, no results outside transactions, a refusal holds only its code.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.StoreAns
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallInDefs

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

/-- Key-values of a good store's size: at most `1024`, each at most `45 + valMax` bytes. -/
def SmallL (l : List KV) : Prop := l.length ≤ 1024 ∧ ∀ kv ∈ l, (kvBytes kv).length ≤ 45 + valMax

theorem smallL_nil : SmallL [] := ⟨by simp, fun _ h => by cases h⟩

/-- A good store's entries: sorted by key, the workload's keys, values at most `valMax` bytes. -/
def GoodV (es : List entry) : Prop :=
  KeysSorted es ∧ (∀ e ∈ es, e.key' ∈ wksL) ∧ ValsLe valMax es

theorem kvsBytes_small (l : List KV) (h : SmallL l) :
    (kvsBytes l).length ≤ 8 + 1024 * (45 + valMax) := by
  have := flatMap_length_le l kvBytes (45 + valMax) h.2
  simp only [kvsBytes, List.length_append, encU64_length]
  have : l.length * (45 + valMax) ≤ 1024 * (45 + valMax) := Nat.mul_le_mul_right _ h.1
  omega

/-- An output with no results and no key-values, its previous key-values of a good store's size, fits a
slice. -/
theorem outputBytes_plain (o : OutM) (h1 : o.res = []) (h2 : o.kvs = []) (h3 : SmallL o.prev) :
    (outputBytes o).length < 2 ^ 63 := by
  have hp := kvsBytes_small _ h3
  have h0 := kvsBytes_small [] smallL_nil
  have hv : valMax = 1048576 := rfl
  simp only [outputBytes, List.length_append, encU64_length, encBool, List.length_singleton, h1, h2,
    List.length_nil, List.flatMap_nil]
  omega

/-- A range of a good store. -/
theorem rangeAll_small (es : List entry) (h : GoodV es) (key e : GoString) (o : ROpt) :
    SmallL (rangeAllL es key e o).1 := by
  have h1 := (rangeAllL_nodup es h.1 key e o).2
  have h2 := kvs_length_le_wks es h.1 h.2.1
  refine ⟨by omega, fun kv hkv => ?_⟩
  exact kvBytes_le es (fun e he => ⟨h.2.1 e he, h.2.2 e he⟩) kv ((rangeAllL_of es key e o).2 kv hkv)

/-- **An answer `rangeMatchL` accepts is no larger than the model's**: as many key-values or fewer,
each one of the model's. -/
theorem rangeMatchL_small (o : ROpt) (got : List KV) (gc : w64) (gm : Bool) (all : List KV)
    (mc : w64) (mm : Bool) (h : rangeMatchL o got gc gm all mc mm = true) (ha : SmallL all) :
    SmallL got := by
  unfold rangeMatchL at h
  dsimp only at h
  obtain ⟨-, -, hlen, hall⟩ := of_decide_eq_true h
  have hn : got.length ≤ all.length := by
    rw [hlen]
    split
    · rename_i hc; omega
    · exact Nat.le_refl _
  refine ⟨Nat.le_trans hn ha.1, fun kv hkv => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hkv
  have hia : i < all.length := Nat.lt_of_lt_of_le hi hn
  have hg : got.getD i ⟨[], zVR⟩ = got[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hA : all.getD i ⟨[], zVR⟩ = all[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some]
  obtain ⟨-, h2⟩ := hall i hi
  split at h2
  · rw [hg, hA] at h2; rw [h2]; exact ha.2 _ (List.getElem_mem hia)
  · rw [hg] at h2; exact ha.2 _ h2.1

/-- **A transaction's run on a good store**: its stores stay good, and every result's key-values are of
a good store's size. -/
theorem runTxL_small (x : InM) (hw : WorkIn x)
    (hops : ∀ op ∈ allOps x, op.Kind' = W64 1 → op.Val'.length ≤ valMax) (pre : List entry) (r : w64) :
    ∀ (t : TxM), TxOps x t → ∀ (kvs : List entry), GoodV kvs →
      GoodV (runTxL x pre kvs r t).1 ∧ ∀ q ∈ (runTxL x pre kvs r t).2.1, SmallL q.kvs := by
  intro t
  induction hn : txMeasure x t using Nat.strongRecOn generalizing t with
  | _ n IH =>
  intro ht kvs hk
  rw [runTxL_unfold]
  simp only
  apply foldl_inv (fun b : RunAcc => GoodV b.1 ∧ ∀ q ∈ b.2.1, SmallL q.kvs)
  · exact ⟨hk, fun q hq => by cases hq⟩
  intro b op hmem hb
  have hop : op ∈ allOps x := ht op (by split at hmem <;> simp [hmem])
  unfold runStepL
  split
  · rename_i h1
    refine ⟨⟨(keysSorted_putIgn _ _ _ _ _ hb.1.1).1, fun e he => ?_,
      valsLe_putIgn hb.1.2.2 _ _ _ _ (hops op hop h1)⟩, fun q hq => ?_⟩
    · rcases mem_putIgnL he with h | h
      · rw [h]; exact putKey_wks x hw op hop h1
      · exact hb.1.2.1 e h
    · rcases List.mem_append.1 hq with hq | hq
      · exact hb.2 q hq
      · rw [List.mem_singleton] at hq; subst hq; exact smallL_nil
  split
  · refine ⟨⟨(keysSorted_delRange _ _ _ hb.1.1).1, fun e he => hb.1.2.1 e (List.mem_filter.1 he).1,
      valsLe_delRange hb.1.2.2 _ _⟩, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hb.2 q hq
    · rw [List.mem_singleton] at hq; subst hq; exact smallL_nil
  split
  · refine ⟨hb.1, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hb.2 q hq
    · rw [List.mem_singleton] at hq; subst hq; exact rangeAll_small _ hb.1 _ _ _
  split
  · have hlt : txMeasure x (nodeTxL x t.idx (sint.Z op.Sub')) < n := by
      rw [← hn]; exact txMeasure_lt x t _ (ne_of_mem_ite hmem)
    obtain ⟨hg', hr'⟩ := IH _ hlt _ rfl (txOps_node x _ _) b.1 hb.1
    refine ⟨hg', fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact hb.2 q hq
    · rcases List.mem_cons.1 hq with hq | hq
      · subst hq; exact smallL_nil
      · exact hr' q hq
  · exact hb

/-- **The model's output at a good store** is of a good store's size, with fewer than `2 ^ 32`
results. -/
theorem mrunL_small (x : InM) (hx : GenIn x) (st : GSt) (hg : kvGood st) :
    SmallL (mrunL x st).2.1.kvs ∧ (∀ q ∈ (mrunL x st).2.1.res, SmallL q.kvs) ∧
      (mrunL x st).2.1.res.length < 2 ^ 32 := by
  obtain ⟨⟨h0, h4, -, -, -, hw, h3⟩, -⟩ := hx
  have hv : GoodV st.kvs := ⟨hg.1.1, hg.1.2, hg.2⟩
  have hnil : SmallL (zOut.kvs) ∧ (∀ q ∈ zOut.res, SmallL q.kvs) ∧ zOut.res.length < 2 ^ 32 :=
    ⟨smallL_nil, (fun q hq => by cases hq), by simp [zOut]⟩
  unfold mrunL
  rcases kind_cases x ⟨h0, h4⟩ with hk | hk | hk | hk
  · rw [if_pos hk]
    exact ⟨rangeAll_small _ hv _ _ _, (fun q hq => by cases hq), by simp [zOut]⟩
  · rw [if_neg (by rw [hk]; decide), if_pos hk]
    split
    · exact hnil
    · exact hnil
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_pos hk]
    dsimp only
    split
    · exact hnil
    · exact hnil
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    dsimp only
    split
    · exact hnil
    split
    · exact hnil
    split
    · exact hnil
    · obtain ⟨-, -, -, -, -, hops, -⟩ := h3 hk
      have hops' : ∀ op ∈ allOps x, op.Kind' = W64 1 → op.Val'.length ≤ valMax := by
        intro op hop hk1
        have := (hops op (by simpa [allOps, nodeOps] using hop)).2.2.2.1 hk1
        exact Nat.le_trans (ignVal_le this.2) (by decide)
      refine ⟨smallL_nil, (runTxL_small x hw hops' st.kvs _ (topTxL x) (txOps_top x) st.kvs hv).2, ?_⟩
      have := runTxL_top_res_le_size x hw st.kvs st.kvs (st.rev + W64 1)
      have := hw.2.1
      dsimp only
      omega

/-- A put's or a delete's previous key-values (`prevOfL`) at a good store are of a good store's size. -/
theorem prevOfL_small (x : InM) (es : List entry) (h : GoodV es) (e : GoString) :
    SmallL (prevOfL x es e) := by
  unfold prevOfL
  split
  · exact rangeAll_small es h _ _ _
  · exact smallL_nil

/-- **The model's previous key-values at a good store** are of a good store's size. -/
theorem mrunL_prev_small (x : InM) (st : GSt) (hg : kvGood st) : SmallL (mrunL x st).2.1.prev := by
  have hv : GoodV st.kvs := ⟨hg.1.1, hg.1.2, hg.2⟩
  unfold mrunL
  split
  · exact smallL_nil
  split
  · split
    · exact smallL_nil
    · exact prevOfL_small x _ hv _
  split
  · dsimp only
    split
    · exact prevOfL_small x _ hv _
    · exact smallL_nil
  · dsimp only
    split
    · exact smallL_nil
    split
    · exact smallL_nil
    split
    · exact smallL_nil
    · exact smallL_nil

/-- **An answer the model allows at a good store, of `call`'s shape, fits a slice.** -/
theorem outBytes_lt (x : InM) (hx : GenIn x) (st : GSt) (hg : kvGood st) (ym : OutM)
    (ho : outOkAt x st ym) (hs : outShape x ym) : (outputBytes ym).length < 2 ^ 63 := by
  obtain ⟨hmk, hmr, hml⟩ := mrunL_small x hx st hg
  have hmp := mrunL_prev_small x st hg
  have hv : valMax = 1048576 := rfl
  by_cases hf : ym.fail = W64 0
  rotate_left
  · rw [hs.1 hf]; exact outputBytes_plain _ rfl rfl smallL_nil
  unfold outOkAt outEqualL at ho
  by_cases h1 : ym.err = true ∨ (mrunL x st).2.1.err = true ∨ ym.fail ≠ (mrunL x st).2.1.fail
  · rw [if_pos h1] at ho; cases ho
  rw [if_neg h1, if_neg (by rw [hf]; exact fun h => h rfl)] at ho
  by_cases h2 : ym.rev ≠ (mrunL x st).2.1.rev
  · rw [if_pos h2] at ho; cases ho
  rw [if_neg h2] at ho
  by_cases hk0 : x.kind = W64 0
  · rw [if_pos hk0] at ho
    have hkb := kvsBytes_small _ (rangeMatchL_small _ _ _ _ _ _ _ ho hmk)
    have hr : ym.res = [] := hs.2.2.1 (Or.inl hk0)
    have hp : ym.prev = [] := hs.2.2.2.2 (by rw [hk0]; decide) (by rw [hk0]; decide)
    have h0 := kvsBytes_small [] smallL_nil
    simp only [outputBytes, List.length_append, encU64_length, encBool, List.length_singleton, hr, hp,
      List.length_nil, List.flatMap_nil]
    omega
  rw [if_neg hk0] at ho
  have hkv : ym.kvs = [] := hs.2.1 hk0
  by_cases hk12 : x.kind = W64 1 ∨ x.kind = W64 2
  · have hp : SmallL ym.prev := by
      rcases hk12 with h | h
      · rw [if_pos h] at ho
        unfold kvsEqualL at ho
        rw [of_decide_eq_true ho]; exact hmp
      · rw [if_neg (by rw [h]; decide), if_pos h] at ho
        rw [Bool.and_eq_true] at ho
        have h2 := ho.2
        unfold kvsEqualL at h2
        rw [of_decide_eq_true h2]; exact hmp
    exact outputBytes_plain _ (hs.2.2.1 (Or.inr hk12)) hkv hp
  rw [if_neg (fun h => hk12 (Or.inl h)), if_neg (fun h => hk12 (Or.inr h))] at ho
  obtain ⟨-, hlen, -, hall⟩ := of_decide_eq_true ho
  have hr : ∀ r ∈ ym.res, (tResBytes r).length ≤ 26 + (8 + 1024 * (45 + valMax)) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hbi : i < (mrunL x st).2.1.res.length := hlen ▸ hi
    have hq := hall i hi
    have e1 : ym.res.getD i (zRes (W64 0)) = ym.res[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have e2 : (mrunL x st).2.1.res.getD i (zRes (W64 0)) = (mrunL x st).2.1.res[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi, Option.getD_some]
    rw [e1, e2] at hq
    have hsm : SmallL ym.res[i].kvs := by
      by_cases hk : ym.res[i].kind = W64 0
      · unfold resEqualL at hq
        rw [hk] at hq
        split at hq
        · cases hq
        rw [if_neg (by decide), if_pos rfl] at hq
        exact rangeMatchL_small _ _ _ _ _ _ _ hq (hmr _ (List.getElem_mem hbi))
      · rw [hs.2.2.2.1 _ (List.getElem_mem hi) hk]; exact smallL_nil
    have := kvsBytes_small _ hsm
    simp only [tResBytes, List.length_append, encU64_length, encBool, List.length_singleton]
    omega
  have hfl := flatMap_length_le _ tResBytes _ hr
  have hzl : ym.res.length ≤ 2 ^ 32 - 1 := by omega
  have : ym.res.length * (26 + (8 + 1024 * (45 + valMax))) ≤
      (2 ^ 32 - 1) * (26 + (8 + 1024 * (45 + valMax))) := Nat.mul_le_mul_right _ hzl
  have hp : ym.prev = [] := hs.2.2.2.2 (fun h => hk12 (Or.inl h)) (fun h => hk12 (Or.inr h))
  simp only [outputBytes, List.length_append, encU64_length, encBool, List.length_singleton, hkv, hp,
    kvsBytes, List.length_nil, List.flatMap_nil]
  omega

end pure

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
