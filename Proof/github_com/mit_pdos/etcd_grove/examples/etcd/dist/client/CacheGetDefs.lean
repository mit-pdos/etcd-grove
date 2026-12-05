/- Lean-first (no Rocq counterpart).

# The cache reader's facts (cachelin step 4, `cacheGet`)

What `cacheGet`'s proof (`Proof/.../dist/client/cacheGet.lean`) needs besides `PendH`'s laws:

* `pendH_readErr`: a reader whose `Get` failed commits lintest's update with the failed read (`errOut`:
  porcupine's failed read constrains nothing, `PStep.errR`; remote's `pendOk_errR`), the KV unchanged.
* `bootForm_kvs`, `stateAt_of_prefix`: a state of the store's pinned fields is the state of its log
  `[] :: σ.changes`, and every log the client saw that reaches its revision agrees with it there.
* `cacheAnswer`: the cache's answer for a key (the entries of the prefix's state `m`, keyed as the
  KV's key-values `s` under the prefix, filtered by the key) is empty exactly when the KV's key-values
  have no entry for the key, and otherwise its first entry is at an index where `s` has that key-value.
* `firedOut_get`: a fired reader's output is `getOut` of the KV state it fired at (txnwork's
  `getOut_eq`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.PendH
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Reply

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

section pure
variable [GooseExts]

/-- A model input of a wire input that decodes to a Get. -/
theorem kvMi_get {G : InPred} {x : VIn G} {k : GoString} (hx : decIn x.1 = some (.get k)) :
    kvMi x = .get k := by
  have h := kvMi_dec x
  rw [hx] at h
  exact (Option.some.inj h).symm

/-- A Get is a read. -/
theorem get_isWrite {G : InPred} {x : VIn G} {k : GoString} (hx : decIn x.1 = some (.get k)) :
    TSo.isWrite (kvMi x) = false := by
  rw [kvMi_get hx]; rfl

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
  unfold bootBase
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
      · simp [List.filter_cons, hk] at h0
      · simp only [List.filter_cons, hk, decide_true, ↓reduceIte, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact ⟨0, b, rfl, rfl, s.filter (fun v => decide (v.key = k)), by simp [List.filter_cons, hbk]⟩
    · have hbk : ¬ b.key = k := by rw [← hab]; exact hk
      have hm' : (a :: m).filter (fun e => decide (e.1 = k)) = m.filter (fun e => decide (e.1 = k)) := by
        simp [List.filter_cons, hk]
      have hs' : (b :: s).filter (fun v => decide (v.key = k)) = s.filter (fun v => decide (v.key = k)) := by
        simp [List.filter_cons, hbk]
      rw [hm', hs']
      refine ⟨ih1, fun e rest he => ?_⟩
      obtain ⟨i, v, h1, h2, h3⟩ := ih2 e rest he
      exact ⟨i + 1, v, by simpa using h1, by simpa using h2, h3⟩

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

/-- **A fired Get's output** is `getOut` of the state it fired at. -/
theorem firedOut_get (e : RRec) (σr : KVState) (o : VOut) (h : FiredOk e σr o) {k : GoString}
    (hx : decIn e.x.1 = some (.get k)) :
    o.1 = getOut (W64 (σr.rev : Int)) (σr.kvs.filter fun v => decide (v.key = k)) := by
  obtain ⟨-, -, hg, hk, rfl⟩ := h
  rw [getOut_eq σr hg.1 k]
  have h1 := (kvOut_good e.x (linkv.absSt σr) hk).1
  have h2 : (TSo.step (kvMi e.x) (linkv.absSt σr)).2 = kvOut (TS.step (kvMi e.x) (linkv.absSt σr)).2 :=
    rfl
  rw [h2, h1, kvMi_get hx]
  rfl

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **A Get's `ioOk`**: the boxing fact (`putFact` is `True` for a non-Put). -/
theorem ioOk_get (γkm : client.KMNames) (x : VIn kvAll) {k : GoString} (hx : decIn x.1 = some (.get k))
    (y : Output) : ⊢ (cacheS (GF := GF) γkm).ioOk (boxIn x.1) (boxOut y) := by
  unfold cacheS
  simp only
  iexists x.1, y
  isplitr
  · ipureintro; exact ⟨rfl, rfl, x.gen.1⟩
  unfold putFact
  rw [hx]
  simp only
  itrivial

/-- `pendH_attempt` with its update at the heap's instances (a proof's `WP` eliminates it). -/
theorem pendH_attemptW (γ : PendHNames) (L : List (Nat × Nat)) (c j : Nat) (x : Input) (E : CoPset)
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
  have h1 : c.σ.rev < 2 ^ 63 := Hok.2.2.2.1.1
  have h2 := Hok.2.2.2.2.2.1.rev
  have h3 := Hpre.2.length_le
  omega

/-- **A failed cache read commits** lintest's update with the failed read's output (see the file
header). -/
theorem pendH_readErr (γkm : client.KMNames) (γ : PendHNames) (x : VIn kvAll)
    (hrd : TSo.isWrite (kvMi x) = false) (K : GoInterface → IProp GF) :
    ⊢ pendCtxH γkm γ -∗ £ 1 -∗ ▷ linAUH γkm γ x.1 K ={⊤}=∗ K (boxOut errOut) := by
  rw [show boxOut errOut = (kvR (GF := GF) kvAll γkm.kv γkm.ch).unk x from rfl]
  iintro #Hinv Hlc HU
  imod (lc_fupd_elim_later (E := ⊤) (P := linAUH γkm γ x.1 K)) $$ Hlc HU with HU
  iunfold pendCtxH at Hinv
  iinv Hinv with Hi Hclose
  try (exact pendHCtxN_top)
  imod bodyH_open γkm γ $$ Hi with ⟨%c, Hv, Hσ, Hch, Hm, Hrs, %Hok, #Hp, Hl⟩
  obtain ⟨s', Hst, Hok'⟩ :=
    (kvPendDec (GF := GF) kvAll γkm.kv γkm.ch).pendOk_errR Hok.2.1 Hok.2.2.2.1 x hrd
  imod commitH_core γkm γ x.1 _ K (⊤ \ ↑pendHCtxN) eappH_top c.h c.s s' Hok.1 Hst $$ HU Hv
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
