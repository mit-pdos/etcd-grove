/- Lean-first (no Rocq counterpart).

# The cache reader's facts (cachelin step 4, `cacheGet`)

What `cacheGet`'s proof (`Proof/.../dist/client/cacheGet.lean`) needs besides `PendH`'s laws:

* `pendH_readErr`: a reader whose `Get` failed commits lintest's update with the failed read (`(x, .err)`:
  the model's failed read changes nothing, `TStep.errR`; `readErrStepH`), the KV unchanged.
* `bootForm_kvs`, `stateAt_of_prefix`: a state of the store's pinned fields is the state of its log
  `[] :: σ.changes`, and every log the client saw that reaches its revision agrees with it there.
* `cacheAnswer`: the cache's answer for a key (the entries of the prefix's state `m`, keyed as the
  KV's key-values `s` under the prefix, filtered by the key) is empty exactly when the KV's key-values
  have no entry for the key, and otherwise its first entry is at an index where `s` has that key-value.
* `rangeOut_cache`: a fired reader's output (the model's range read of the key at the state it fired at) is
  the output of the key's key-values there (`kvOfE`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_txnlin
open go_etcd_io.etcd.server.v3.etcdserver
open Classical

section pure
variable [GooseExts]

/-- A read's failed answer is a model step that keeps every invariant. -/
theorem readErrStepH {x : InM} (hx : RdIn x) {s : linkv.PSet GSt InM} {st : GSt} {M : GMap Nat InM}
    {nx : Nat} (H : PendOkH s st M nx) :
    ∃ s', tSeq.step s (x, .err) = some s' ∧ PendOkH s' st M nx := by
  obtain ⟨c, hc, hst, hp⟩ := H.cfg
  subst hst
  have hw : isWriteL x = false := by
    have h := hx.1
    unfold isWriteK at h
    unfold isWriteL
    revert h
    by_cases h0 : x.kind = W64 0 <;> by_cases h3 : x.kind = W64 3 <;> simp_all
  obtain ⟨S', h1, h2, h3⟩ := tSeq_of_step hc (TStep.errR c x hw)
  exact ⟨S', h1, h3, H.fresh, ⟨_, h2, rfl, hp⟩⟩

/-- **A state of the pinned fields is its log's state** at its revision. -/
theorem bootForm_kvs {σ : KVState} (hb : BootForm σ) :
    σ.kvs = mvcc.stateAt ([] :: σ.changes) σ.changes.length := by
  have h0 := runFrom_stateAt ([] :: σ.changes) σ.changes.length 0 (by simp)
  simp only [Nat.zero_add, List.drop_succ_cons, List.drop_zero,
    List.take_of_length_le (Nat.le_refl _)] at h0
  rw [KVState.kvs_eq, ← h0, hb.1, hb.2]
  congr 1
  have e : mvcc.stateAt ([] :: σ.changes) 0 = [] := by
    simp [mvcc.stateAt, mvcc.stateAfter, mvcc.applyChanges]
  have e2 : mvcc.stateAt [[], []] 0 = [] := by
    simp [mvcc.stateAt, mvcc.stateAfter, mvcc.applyChanges]
  rw [e]
  unfold cacheBootBase
  rw [e2, kvs_storeOf [] List.Pairwise.nil]

/-- **Two logs, prefixes of one, agree up to the shorter's end.** -/
theorem stateAt_of_prefix {L P M : mvcc.Log} (hL : L <+: M) (hP : P <+: M) (h : Nat)
    (hl : h < L.length) (hp : P.length = h + 1) : mvcc.stateAt L h = mvcc.stateAt P h := by
  unfold mvcc.stateAt
  congr 1
  rw [List.prefix_iff_eq_take.mp hL, List.prefix_iff_eq_take.mp hP, List.take_take,
    List.take_take, hp, Nat.min_eq_left (by omega)]
  rw [Nat.min_self]

/-- The entries of a key, index by index (see `cacheAnswer`). -/
theorem filterKey_zip (k : GoString) :
    ∀ (m : KvMap) (s : List EtcdKv), m.map Prod.fst = s.map EtcdKv.key →
      (m.filter (fun e => decide (e.1 = k)) = [] → s.filter (fun v => decide (v.key = k)) = []) ∧
      ∀ e rest, m.filter (fun e => decide (e.1 = k)) = e :: rest →
        ∃ (i : Nat) (v : EtcdKv), m[i]? = some e ∧ s[i]? = some v ∧ ∃ rest', s.filter (fun v => decide (v.key = k)) = v :: rest'
  | [], s, h => by
    have : s = [] := by simpa using h.symm
    subst this
    refine ⟨fun _ => rfl, fun e rest he => ?_⟩
    simp at he
  | a :: m, [], h => by simp at h
  | a :: m, b :: s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hab, hms⟩ := h
    obtain ⟨ih1, ih2⟩ := filterKey_zip k m s hms
    by_cases hk : a.1 = k
    · have hbk : b.key = k := by rw [← hab]; exact hk
      refine ⟨fun h0 => ?_, fun e rest he => ?_⟩
      · simp [hk] at h0
      · simp only [List.filter_cons, hk, decide_true, ↓reduceIte, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨0, b, rfl, rfl, s.filter (fun v => decide (v.key = k)), by simp [hbk]⟩
    · have hbk : ¬ b.key = k := by rw [← hab]; exact hk
      have hm' : (a :: m).filter (fun e => decide (e.1 = k)) = m.filter (fun e => decide (e.1 = k)) := by
        simp [hk]
      have hs' : (b :: s).filter (fun v => decide (v.key = k)) = s.filter (fun v => decide (v.key = k)) := by
        simp [hbk]
      rw [hm', hs']
      refine ⟨ih1, fun e rest he => ?_⟩
      obtain ⟨i, v, h1, h2, h3⟩ := ih2 e rest he
      exact ⟨i + 1, v, by simpa using h1, by simpa using h2, h3⟩

/-- **The entries of a key, index by index** (the cache's reply against the KV's key-values): the two filtered
lists have one length, and their `j`th elements are at one index of the unfiltered lists. -/
theorem filterKey_idx (k : GoString) :
    ∀ (m : KvMap) (s : List EtcdKv), m.map Prod.fst = s.map EtcdKv.key →
      (m.filter (fun e => decide (e.1 = k))).length = (s.filter (fun v => decide (v.key = k))).length ∧
      ∀ (j : Nat) (e : KvEntry) (v : EtcdKv), (m.filter (fun e => decide (e.1 = k)))[j]? = some e →
        (s.filter (fun v => decide (v.key = k)))[j]? = some v → ∃ i : Nat, m[i]? = some e ∧ s[i]? = some v
  | [], s, h => by
    have : s = [] := by simpa using h.symm
    subst this
    exact ⟨rfl, fun j e v he _ => by simp at he⟩
  | a :: m, [], h => by simp at h
  | a :: m, b :: s, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hab, hms⟩ := h
    obtain ⟨ih1, ih2⟩ := filterKey_idx k m s hms
    by_cases hk : a.1 = k
    · have hbk : b.key = k := by rw [← hab]; exact hk
      have hm' : (a :: m).filter (fun e => decide (e.1 = k)) = a :: m.filter (fun e => decide (e.1 = k)) := by
        simp [hk]
      have hs' : (b :: s).filter (fun v => decide (v.key = k)) = b :: s.filter (fun v => decide (v.key = k)) := by
        simp [hbk]
      rw [hm', hs']
      refine ⟨by simp [ih1], fun j e v he hv => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at he hv
        exact ⟨0, by simp [he], by simp [hv]⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at he hv
        obtain ⟨i, h1, h2⟩ := ih2 j e v he hv
        exact ⟨i + 1, by simpa using h1, by simpa using h2⟩
    · have hbk : ¬ b.key = k := by rw [← hab]; exact hk
      have hm' : (a :: m).filter (fun e => decide (e.1 = k)) = m.filter (fun e => decide (e.1 = k)) := by
        simp [hk]
      have hs' : (b :: s).filter (fun v => decide (v.key = k)) = s.filter (fun v => decide (v.key = k)) := by
        simp [hbk]
      rw [hm', hs']
      refine ⟨ih1, fun j e v he hv => ?_⟩
      obtain ⟨i, h1, h2⟩ := ih2 j e v he hv
      exact ⟨i + 1, by simpa using h1, by simpa using h2⟩

/-- Under a prefix covering the key, the key's key-values are the same. -/
theorem underPfx_filterKey (pfx k : GoString) (hk : pfx <+: k) (kvs : List EtcdKv) :
    (txn.underPfx pfx kvs).filter (fun v => decide (v.key = k)) =
      kvs.filter (fun v => decide (v.key = k)) := by
  unfold txn.underPfx
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  by_cases h : v.key = k
  · subst h; simp [hk]
  · simp [h]

/-- **The cache's answer for a key** (see the file header): `s` the KV's key-values `kvs` under the prefix,
the key under the prefix. -/
theorem cacheAnswer (pfx k : GoString) (hk : pfx <+: k) (kvs : List EtcdKv) (m : KvMap)
    (hm : m.map Prod.fst = (txn.underPfx pfx kvs).map EtcdKv.key) :
    (m.filter (fun e => decide (e.1 = k)) = [] → kvs.filter (fun v => decide (v.key = k)) = []) ∧
      ∀ e rest, m.filter (fun e => decide (e.1 = k)) = e :: rest →
        ∃ (i : Nat) (v : EtcdKv), m[i]? = some e ∧ (txn.underPfx pfx kvs)[i]? = some v ∧
          ∃ rest', kvs.filter (fun v => decide (v.key = k)) = v :: rest' := by
  have hf : (txn.underPfx pfx kvs).filter (fun v => decide (v.key = k)) =
      kvs.filter (fun v => decide (v.key = k)) := by
    unfold txn.underPfx
    rw [List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases h : v.key = k
    · subst h; simp [hk]
    · simp [h]
  obtain ⟨h1, h2⟩ := filterKey_zip k m _ hm
  rw [hf] at h1 h2
  exact ⟨h1, h2⟩

/-- **The model's read of a key** at a state of etcd's: the state's key-values at the key (`kvOfE`), their count,
at the state's revision. -/
theorem rangeOut_cache (σ : KVState) (k : GoString) :
    (mrunL (cacheRangeM k) (gstOf σ)).2.1 =
      ⟨false, W64 0, W64 (σ.rev : Int), W64 0, false, [],
        (σ.kvs.filter (fun v => decide (v.key = k))).map kvOfE,
        W64 ((σ.kvs.filter (fun v => decide (v.key = k))).length : Int), false, []⟩ := by
  have hf : ∀ l : List EtcdKv, ((l.map entOf).filter (fun x => inRangeL x.key' k [])).map
      (fun x => (⟨x.key', x.r'⟩ : KV)) = (l.filter fun v => decide (v.key = k)).map kvOfE := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have e : inRangeL (entOf a).key' k [] = decide (a.key = k) := by
        simp only [inRangeL, entOf, ite_true]; congr
      rw [List.map_cons, List.filter_cons, List.filter_cons, e]
      by_cases h : a.key = k
      · subst h
        simp only [_root_.decide_true, ↓reduceIte, List.map_cons, ih]
        rfl
      · simp only [h, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
  unfold mrunL rangeAllL
  simp [cacheRangeM, gstOf, effOrderL, moreL, hf, zOut]

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `pendH_attempt` with its update at the heap's instances (a proof's `WP` eliminates it). -/
theorem pendH_attemptW (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : InM) (E : CoPset)
    (hE : ↑slotsN ⊆ E) :
    ⊢ slotsCtx (GF := GF) γ L -∗ slotTok γ c j ={E}=∗ slotUsed γ c j x ∗ attempted γ x :=
  pendH_attempt γ L c j x E hE

/-- **A lower bound of the KV's changes is short** (the store's revision fits a signed word: `kvGood`). -/
theorem pendH_lb_len (γkm : client.KMNames) (γ : PendHNames) (l : List (List mvcc.Change)) :
    ⊢ pendCtxH (GF := GF) γkm γ -∗ monoListLbOwn γkm.ch l ={⊤}=∗ ⌜l.length < 2 ^ 63⌝ := by
  iintro #Hinv #Hl
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hlist⟩
  ihave %Hpre := mono_list_auth_lb_valid γkm.ch 1 c.σ.changes l $$ Hch Hl
  imod Hclose $$ [Hv Hσ Hch Hm Hrs Hlist] with -
  · iapply bodyH_close γkm γ c.h c.s c.σ c.M c.nx c.rs Hok c.σ.changes c.σ.rev rfl rfl
    iframe Hv Hσ Hch Hm Hrs Hp Hlist
  imodintro
  ipureintro
  have h1 : c.σ.rev < 2 ^ 63 := Hok.2.2.2.2.2.1
  have h2 := Hok.2.2.2.2.1.rev
  have h3 := Hpre.2.length_le
  omega

/-- **A failed cache read commits** lintest's update with the failed read (see the file header). -/
theorem pendH_readErr (γkm : client.KMNames) (γ : PendHNames) (x : InM) (hrd : RdIn x)
    (K : DH → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ £ 1 -∗ ▷ linAUH γ K ={⊤}=∗ K (x, .err) := by
  iintro #Hinv Hlc HU
  imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γ K)) $$ Hlc HU with HU
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  obtain ⟨s', Hst, Hok'⟩ := readErrStepH hrd Hok.2.1
  imod commitH_core γ (x, .err) K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s' Hok.1 Hst $$ HU Hv
    with ⟨Hv, %Hr', HK⟩
  imod HK with HK
  imod Hclose $$ [Hv Hσ Hch Hm Hrs Hl] with -
  · iapply bodyH_close γkm γ _ s' c.σ c.M c.nx c.rs
      ⟨Hr', Hok', Hok.2.2.1, Hok.2.2.2.1, Hok.2.2.2.2.1, Hok.2.2.2.2.2.1, Hok.2.2.2.2.2.2⟩
      c.σ.changes c.σ.rev rfl rfl
    iframe Hv Hσ Hch Hm Hrs Hp Hl
  imodintro
  iexact HK

end laws

end etcd_dist_client
end EtcdGrove
end Perennial
