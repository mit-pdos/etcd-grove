/- Lean-first (no Rocq counterpart).

# The watch workload's previous key-values and filters (#101 item 11, I-W)

`RunWatch` (`examples/etcd/dist/client/watch.go`) opens its watch of `wk/` with `WithPrevKV`,
`WithFilterDelete` and `WithFragment`, and a second watch of `wk/` with `WithFilterPut`; it reads the
first with `collectPrev` (`etcdstart.Collect` that also keeps each event's `PrevKv`), checks the previous
key-values with `checkPrev` and the second watch with `checkNoEvent`. This file has what their specs and
`RunWatch`'s proof are written in:

* `putsRec k evs`: the record of the key `k` after the puts `evs` in order (each of its key with its value
  at its revision, no lease), as `putKv` makes it: what `checkPrev` computes (its loop over the events
  before the `i`-th) and compares a previous key-value with.
* The plan's log (`etcd_partition.WkLog`: revisions `0`, `1` empty, every later one a put of the plan) has
  no delete, and its states are the puts' records: `wk_revEvents_put` (every event of a revision of a state
  whose log is one is a put), so a filter of deletes drops nothing and a filter of puts drops everything
  (`rangeEvents_noDel`, `rangeEvents_noDel_put`); `putsRec_wk` (the state at revision `1 + i` of such a log
  whose revisions `2 + j` are the puts `evs[j]` is `putsRec` of `evs.take i`).
* `stateOkP o Q`: a response of `Watch_dist`'s channel read with its events' `PrevKv` pointers
  (`respPkOk`, `eventsPkAt`); `isRespChan_of_statePD`.
* `prevF γ P k rev p`: the `PrevKv` pointer `p` of a watched put of `k` at `rev`: nil, or a `*KeyValue`
  holding `k`'s record at `rev - 1` in a log the client saw, a watchkv log of the plan.
* `putsRec_of_prevF`: the checks' premise, from those and the events' `revAtK` facts.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.WatchWorkDefs
public import Spec.go_etcd_io.etcd.client.v3.WithPrevKV
public import Spec.go_etcd_io.etcd.client.v3.WithFilterPut
public import Spec.go_etcd_io.etcd.client.v3.WithFilterDelete
public import Spec.go_etcd_io.etcd.client.v3.WithFragment

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3
  go_etcd_io.etcd.server.v3.etcdserver mvcc
open etcd_dist etcdstart

section pure
variable [GooseExts]

/-! ## The records of a list of puts -/

/-- **One event's step of `putsRec` for the key `k`** (I-W): a put of `k` makes its record the put's
(modified at its revision, version one more, its value, no lease; created at its revision if `k` had
none), any other event leaves it. -/
def putsStep (k : GoString) (o : Option KVRec) (e : wev) : Option KVRec :=
  if e.Key' = k then some (match o with
    | some r => { r with modRev := e.Rev', version := r.version + W64 1, value := e.Val', lease := W64 0 }
    | none => ⟨e.Rev', e.Rev', W64 1, e.Val', W64 0⟩)
  else o

/-- **The record of the key `k` after the puts `evs`**, in order (I-W; see the file header): what
`checkPrev` compares a watched previous key-value with. -/
def putsRec (k : GoString) (evs : List wev) : Option KVRec := evs.foldl (putsStep k) none

theorem putsRec_nil (k : GoString) : putsRec k [] = none := rfl

theorem putsRec_snoc (k : GoString) (evs : List wev) (e : wev) :
    putsRec k (evs ++ [e]) = putsStep k (putsRec k evs) e := by
  unfold putsRec; rw [List.foldl_append]; rfl

/-! ## The states of a log of the plan -/

theorem stateAt_succ' (L : Log) (n : Nat) (h : n + 1 < L.length) :
    stateAt L (n + 1) = applyChanges (W64 ((n + 1 : Nat) : Int)) (stateAt L n) L[n + 1] := by
  unfold stateAt
  rw [List.take_add_one (i := n + 1), List.getElem?_eq_getElem h, Option.toList_some,
    stateAfter_append, List.length_take, Nat.min_eq_left (by omega)]

theorem stateAt_take' (L : Log) (m n : Nat) (h : n < m) : stateAt (L.take m) n = stateAt L n := by
  unfold stateAt
  rw [List.take_take, Nat.min_eq_left (by omega)]

/-- Revisions `0` and `1` of a watchkv log leave nothing. -/
theorem stateAt_wk_low {P : List (GoString × GoString)} {L : Log} (h : etcd_partition.WkLog P L)
    (n : Nat) (hn : n ≤ 1) : stateAt L n = [] := by
  match L with
  | [] => simp [stateAt, stateAfter]
  | [a] =>
    have ha : a = [] := h.1 0 a (by omega) (by simp)
    subst ha
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;>
      simp [stateAt, stateAfter, applyChanges]
  | a :: b :: rest =>
    have ha : a = [] := h.1 0 a (by omega) (by simp)
    have hb : b = [] := h.1 1 b (by omega) (by simp)
    subst ha hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl <;>
      simp [stateAt, stateAfter, applyChanges, List.zipIdx]

/-- **A later revision of a watchkv log is one put of the plan**, without a lease. -/
theorem stateAt_wk_put {P : List (GoString × GoString)} {L : Log} (h : etcd_partition.WkLog P L)
    (n : Nat) (h1 : 1 ≤ n) (hl : n + 1 < L.length) :
    ∃ k v, (k, v) ∈ P ∧ L[n + 1]? = some [Change.put k v (W64 0)] ∧
      stateAt L (n + 1) = putKv (W64 ((n + 1 : Nat) : Int)) k v (W64 0) (stateAt L n) := by
  have hx : L[n + 1]? = some L[n + 1] := List.getElem?_eq_getElem hl
  obtain ⟨k, v, hkv, hcs⟩ := h.2 (n + 1) L[n + 1] (by omega) hx
  refine ⟨k, v, hkv, by rw [hx, hcs], ?_⟩
  rw [stateAt_succ' L n hl, hcs]
  simp [applyChanges, applyChange]

/-- **Every key-value of a state of a watchkv log was created at revision `2` or later.** -/
theorem wk_createRev {P : List (GoString × GoString)} {L : Log} (h : etcd_partition.WkLog P L)
    (h63 : L.length < 2 ^ 63) :
    ∀ n, n < L.length → ∀ k kv, findKey k (stateAt L n) = some kv → 2 ≤ sint.Z kv.createRev := by
  intro n
  induction n with
  | zero => intro _ k kv hk; rw [stateAt_wk_low h 0 (by omega)] at hk; simp [findKey] at hk
  | succ n ih =>
    intro hn k kv hk
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · rw [stateAt_wk_low h (n + 1) (by omega)] at hk; simp [findKey] at hk
    obtain ⟨k', v', -, -, hs⟩ := stateAt_wk_put h n h1 hn
    rw [hs] at hk
    have hsrt := stateAt_sorted L n
    by_cases hkk : k' = k
    · subst hkk
      rw [findKey_putKv_self_eq hsrt] at hk
      cases hold : findKey k' (stateAt L n) with
      | none =>
        rw [hold] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        simp only
        have : sint.Z (W64 ((n + 1 : Nat) : Int)) = n + 1 := by word
        omega
      | some old =>
        rw [hold] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        exact ih (by omega) k' old hold
    · rw [findKey_putKv_other hsrt _ k k' v' _ hkk] at hk
      exact ih (by omega) k kv hk

/-- The events of one put of a key `k` on the state `s`: one, the put's key-value. -/
theorem evsOfRevM_put1 (m : Nat) (s : List EtcdKv) (k v : GoString) (l : w64) :
    evsOfRevM m s [Change.put k v l] = ((findKey k (putKv (W64 m) k v l s)).map (evOfKv m)).toList := by
  unfold evsOfRevM changeKv
  generalize W64 (m : Int) = r
  cases h : findKey k (putKv r k v l s) <;> simp [applyChanges, applyChange, h]

/-- **Every event of a revision of a state whose log through `x` is a watchkv log is a put** (I-W). -/
theorem wk_revEvents_put {P : List (GoString × GoString)} (σ : KVState) (x : Nat)
    (hok : kvLogOkTo σ x) (hw : etcd_partition.WkLog P (σ.log.take (x + 1))) (m : Nat) (hm : m ≤ x) :
    ∀ ev ∈ σ.revEvents m, ev.del = false := by
  obtain ⟨hl, -⟩ := client.kvLogOkTo_len hok
  have hrx := hok.2.1
  have h63 := hok.2.2.1
  intro ev hev
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · unfold KVState.revEvents KVState.changesAt at hev
    simp [evsOfRevM] at hev
  have e := revEvents_kvStateOf σ.log (lt := σ.leases) m h0 (by omega)
  rw [← hok.1] at e
  rw [e] at hev
  have hLtl : (σ.log.take (x + 1)).length = x + 1 := by rw [List.length_take]; omega
  have hget : σ.log.getD m [] = (σ.log.take (x + 1)).getD m [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
  rw [hget, ← stateAt_take' σ.log (x + 1) (m - 1) (by omega)] at hev
  generalize σ.log.take (x + 1) = Lt at hev hw hLtl
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hx : Lt[m]? = some Lt[m] := List.getElem?_eq_getElem (by omega)
    have := hw.1 m Lt[m] hm2 hx
    rw [List.getD_eq_getElem?_getD, hx, Option.getD_some, this] at hev
    simp [evsOfRevM] at hev
  obtain ⟨k, v, -, hcs, -⟩ := stateAt_wk_put hw (m - 1) (by omega) (by omega)
  rw [show m - 1 + 1 = m by omega] at hcs
  rw [List.getD_eq_getElem?_getD, hcs, Option.getD_some, evsOfRevM_put1] at hev
  have hsrt := stateAt_sorted Lt (m - 1)
  rw [findKey_putKv_self_eq hsrt] at hev
  simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hev
  subst hev
  have hcr : ∀ kv, findKey k (stateAt Lt (m - 1)) = some kv → 2 ≤ sint.Z kv.createRev :=
    fun kv hkv => wk_createRev hw (by omega) (m - 1) (by omega) k kv hkv
  unfold evOfKv
  cases hold : findKey k (stateAt Lt (m - 1)) with
  | none =>
    have : sint.Z (W64 (m : Int)) = m := by word
    simp only
    rw [if_neg]
    intro hz; rw [hz] at this; simp at this; omega
  | some old =>
    have h2 := hcr old hold
    simp only
    rw [if_neg]
    intro hz; rw [hz] at h2; simp at h2

/-- An event the watch keeps, when it is a put: as `o`'s filter of puts says. -/
theorem evKept_put (o : OpFull) (ev : EvM) (h : ev.del = false) :
    evKept o ev = !o.base.filterPut := by
  unfold evKept; rw [h]; cases o.base.filterPut <;> cases o.base.filterDelete <;> rfl

/-- **Without deletes, a filter of deletes drops nothing** (I-W): two watches of the same range and the
same filter of puts have the same events. -/
theorem rangeEvents_noDel (σ : KVState) (o o' : OpFull) (lo hi : Nat)
    (hk : o'.key = o.key) (he : o'.base.rangeEnd = o.base.rangeEnd)
    (hp : o'.base.filterPut = o.base.filterPut)
    (hnd : ∀ m, lo ≤ m → m < hi → ∀ ev ∈ σ.revEvents m, ev.del = false) :
    σ.rangeEvents o lo hi = σ.rangeEvents o' lo hi := by
  unfold KVState.rangeEvents
  apply List.filter_congr
  intro ev hev
  obtain ⟨l, hl, hevl⟩ := List.mem_flatten.1 hev
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range'_1] at hm
  have hd := hnd m hm.1 (by omega) ev hevl
  rw [evKept_put o ev hd, evKept_put o' ev hd, hk, he, hp]

/-- **Without deletes, a filter of puts drops everything** (I-W). -/
theorem rangeEvents_noDel_put (σ : KVState) (o : OpFull) (lo hi : Nat) (hp : o.base.filterPut = true)
    (hnd : ∀ m, lo ≤ m → m < hi → ∀ ev ∈ σ.revEvents m, ev.del = false) :
    σ.rangeEvents o lo hi = [] := by
  unfold KVState.rangeEvents
  rw [List.filter_eq_nil_iff]
  intro ev hev
  obtain ⟨l, hl, hevl⟩ := List.mem_flatten.1 hev
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range'_1] at hm
  have hd := hnd m hm.1 (by omega) ev hevl
  rw [evKept_put o ev hd, hp]
  simp

/-- **A watchkv log's state at revision `1 + i` is the puts' records** (I-W): when its revisions
`2 + j`, `j < i`, are the puts `evs[j]`, a key's record there is `putsRec` of the first `i` puts. -/
theorem putsRec_wk {P : List (GoString × GoString)} {L : Log} (hw : etcd_partition.WkLog P L)
    (evs : List wev) (k : GoString) :
    ∀ i, i ≤ evs.length → 1 + i < L.length →
      (∀ j e, j < i → evs[j]? = some e →
        sint.Z e.Rev' = 2 + j ∧ L[2 + j]? = some [Change.put e.Key' e.Val' (W64 0)]) →
      (findKey k (stateAt L (1 + i))).map KVRec.ofKv = putsRec k (evs.take i) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _
    rw [stateAt_wk_low hw _ (by omega)]
    simp [findKey, putsRec]
  | succ i ih =>
    intro hi hl hev
    have hei : evs[i]? = some evs[i] := List.getElem?_eq_getElem (by omega)
    obtain ⟨hrev, hL⟩ := hev i evs[i] (by omega) hei
    have ih' := ih (by omega) (by omega) (fun j e hj he => hev j e (by omega) he)
    rw [List.take_add_one, hei, Option.toList_some, putsRec_snoc, ← ih']
    obtain ⟨k', v', -, hcs, hs⟩ := stateAt_wk_put hw (1 + i) (by omega) (by omega)
    rw [show 1 + i + 1 = 2 + i by omega] at hcs hs
    rw [hL] at hcs
    simp only [Option.some.injEq, List.cons.injEq, Change.put.injEq, and_true] at hcs
    obtain ⟨rfl, rfl⟩ := hcs
    rw [show 1 + (i + 1) = 2 + i by omega, hs]
    have hsrt := stateAt_sorted L (1 + i)
    have hrw : W64 ((2 + i : Nat) : Int) = evs[i].Rev' := by
      have : sint.Z evs[i].Rev' < 2 ^ 63 := by word
      word
    unfold putsStep
    by_cases hkk : evs[i].Key' = k
    · rw [if_pos hkk]
      rw [← hkk, findKey_putKv_self_eq hsrt, hrw]
      cases findKey evs[i].Key' (stateAt L (1 + i)) <;> rfl
    · rw [if_neg hkk, findKey_putKv_other hsrt _ k _ _ _ hkk]

end pure

/-! ## The responses, with their previous key-values -/

section resp
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **What a response of `Watch_dist`'s channel says, with its events' `PrevKv` pointers** (I-W):
`etcdstart.stateOkD`, the pointers read at the same state (`respPkOk`), and the response's events'
`PrevKv` fields (`eventsPkAt`). -/
def stateOkP (o : OpFull) (Q : KVState → IProp GF) : RespOk GF :=
  fun c c' v r => iprop(∃ σ : KVState,
    □ (⌜¬ watchErr v ∧ (r.events ≠ [] ∨ r.isProgressNotify = true)⌝ → □ Q σ) ∗
    watchStateRespOk o σ c c' v r ∗ respPkOk o σ c c' r ∗ eventsPkAt v.Events' r.events)

instance stateOkP_persistent (o : OpFull) (Q : KVState → IProp GF) (c c' : w64)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) :
    Persistent (stateOkP (GF := GF) o Q c c' v r) := by
  unfold stateOkP; infer_instance

/-- `Watch_dist`'s channel is one at `stateOkP`. -/
theorem isRespChan_of_statePD (ch : Loc) (γk : KVNames) (γ : EtcdWatchNames) (o : OpFull)
    (Q : KVState → IProp GF) (Au : IProp GF) :
    isSpsc (GF := GF) γ.spsc ch (watchStateElemPD γk γ o Q Au) (fun _ => iprop(True)) ⊢
      isRespChan ch γ (stateOkP o Q) := by
  iintro #Hsp
  unfold isRespChan
  iexists watchStateElemPD γk γ o Q Au
  iframe Hsp
  iintro !> %i %v HP
  unfold watchStateElemPD respAtP watchStateRespOkP
  icases HP with ⟨%r, %σ, %c, %c', ⟨#Hr, #Hpk⟩, #HQ, #Hc, #Hc', ⟨#Hok, #Hpo⟩, -⟩
  imodintro
  unfold respElemOk stateOkP
  iexists r, c, c'
  iframe Hr Hc Hc'
  iexists σ
  iframe HQ Hok Hpo Hpk

/-- A `stateOkP` response's close error is one grpc's `status` accepts. -/
theorem stateOkP_closeErr (o : OpFull) (Q : KVState → IProp GF) (c c' : w64)
    (v : go_etcd_io.etcd.client.v3.WatchResponse) (r : RespModel) :
    stateOkP (GF := GF) o Q c c' v r ⊢ statusErrOk v.closeErr' := by
  unfold stateOkP watchStateRespOk
  iintro ⟨%σ, -, (⟨%H, #He⟩ | %H | %H | ⟨%H, -⟩), -, -⟩
  · iapply closeErrOk_status $$ He
  all_goals
    have hn : v.closeErr' = GoInterface.nil :=
      Classical.byContradiction fun h => H.1 (Or.inl h)
    rw [hn]; iapply statusErrOk_nil

/-- **The `PrevKv` pointer `p` of a watched put of `k` at `rev`** (I-W; persistent): nil, or a
`*KeyValue` holding the record of `k` at `rev - 1` in a log the client saw, a watchkv log of the plan
`P`. -/
def prevF (γ : KMNames) (P : List (GoString × GoString)) (k : GoString) (rev : w64) (p : Loc) :
    IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (L : Log) (rc : KVRec), kmLog γ L ∗
    ⌜etcd_partition.WkLog P L ∧ sint.nat rev - 1 < L.length ∧
      (findKey k (stateAt L (sint.nat rev - 1))).map KVRec.ofKv = some rc⌝ ∗
    kvValAt p (rc.toKv k))

instance prevF_persistent (γ : KMNames) (P : List (GoString × GoString)) (k : GoString) (rev : w64)
    (p : Loc) : Persistent (prevF (GF := GF) γ P k rev p) := by
  unfold prevF; infer_instance

/-- **`checkPrev`'s premise** (I-W): from each event's plan fact (a put at `2 + i` of its key and value,
`revAtK`) and its pointer's `prevF`, a non-nil pointer holds the key's `putsRec` of the events before. -/
theorem putsRec_of_prevF (γ : KMNames) (P : List (GoString × GoString)) (evs : List wev)
    (ps : List Loc) :
    (□ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs[i]? = some e⌝ -∗ ⌜ps[i]? = some p⌝ -∗
        planEvF (GF := GF) (etcd_partition.revAtK γ) P i e ∗ prevF γ P e.Key' e.Rev' p) ∗
      (□ ∀ (i : Nat) (e : wev), ⌜evs[i]? = some e⌝ -∗ etcd_partition.revAtK γ (2 + i) e.Key' e.Val') ⊢
    □ ∀ (i : Nat) (e : wev) (p : Loc), ⌜evs[i]? = some e⌝ -∗ ⌜ps[i]? = some p⌝ -∗ ⌜p ≠ null⌝ -∗
      ∃ r : KVRec, ⌜putsRec e.Key' (evs.take i) = some r⌝ ∗ kvValAt p (r.toKv e.Key') := by
  iintro ⟨#Hall, #Hrev⟩ !> %i %e %p %he %hp %hnn
  ihave ⟨Hpl, Hpf⟩ := Hall $$ %i %e %p %he %hp
  iunfold planEvF at Hpl
  icases Hpl with ⟨%Hpe, -⟩
  iunfold prevF at Hpf
  icases Hpf with (%Hn | ⟨%L, %rc, #HL, %HLp, #Hkv⟩)
  · exact absurd Hn hnn
  obtain ⟨hwk, hlen, hrec⟩ := HLp
  have hi2 : sint.nat e.Rev' - 1 = 1 + i := by
    show (sint.Z e.Rev').toNat - 1 = 1 + i
    rw [Hpe.2.1]; omega
  rw [hi2] at hlen hrec
  icases kmLog_lb γ L $$ HL with ⟨%l, #Hlb, %HLl⟩
  -- the earlier events' revisions in `L`
  ihave %Hev : ⌜∀ j e', j < i → evs[j]? = some e' →
      sint.Z e'.Rev' = 2 + j ∧ L[2 + j]? = some [Change.put e'.Key' e'.Val' (W64 0)]⌝ $$ []
  · iapply BI.pure_forall.2; iintro %j
    iapply BI.pure_forall.2; iintro %e'
    by_cases hj : j < i ∧ evs[j]? = some e'
    · ihave #Hr := Hrev $$ %j %e' %hj.2
      ihave ⟨Hpl', -⟩ := Hall $$ %j %e' %(ps[j]?.getD null) %hj.2 %(by
        have : j < ps.length := by
          have := (List.getElem?_eq_some_iff.mp hp).1
          omega
        simp [List.getElem?_eq_getElem this])
      iunfold planEvF at Hpl'
      icases Hpl' with ⟨%Hpe', -⟩
      iunfold etcd_partition.revAtK at Hr
      icases Hr with ⟨%l', #Hlb', %Hl'⟩
      ihave %Hp := mono_list_lb_valid γ.ch l l' $$ Hlb Hlb'
      ipureintro
      intro _ _
      refine ⟨Hpe'.2.1, ?_⟩
      have h2L : 2 + j < L.length := by omega
      have hr1 : 2 + j < ([] :: l : Log).length := by have := HLl.length_le; omega
      have hr2 : 2 + j < ([] :: l' : Log).length := (List.getElem?_eq_some_iff.mp Hl').1
      have e1 : L[2 + j]? = ([] :: l : Log)[2 + j]? := by
        obtain ⟨t, ht⟩ := HLl
        rw [← ht, List.getElem?_append_left h2L]
      have e2 : ([] :: l : Log)[2 + j]? = ([] :: l' : Log)[2 + j]? := by
        rcases Hp with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · rw [show ([] :: (l ++ t) : Log) = ([] :: l) ++ t from rfl, List.getElem?_append_left hr1]
        · rw [show ([] :: (l' ++ t) : Log) = ([] :: l') ++ t from rfl, List.getElem?_append_left hr2]
      rw [e1, e2, Hl']
    · ipureintro; intro hj' he'; exact absurd ⟨hj', he'⟩ hj
  have hi : i ≤ evs.length := by have := (List.getElem?_eq_some_iff.mp he).1; omega
  have := putsRec_wk hwk evs e.Key' i hi hlen Hev
  rw [hrec] at this
  iexists rc
  iframe Hkv
  ipureintro; exact this.symm

end resp

end etcd_dist_client
end EtcdGrove
end Perennial
