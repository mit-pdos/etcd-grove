/-
Lean-first (no Rocq counterpart).

# linkvtxn: the client's transactions of linkv shape, for the kubernetes client

What is left of the old (linkv) model's call path (until the kv scw rework, 2026-12-05) that the
kubernetes client (`client/v3/kubernetes`: `KvCommit`, `View`; k8s's `etcd3/EtcdClientInProc`,
`k8s/dist/EtcdClientDist`) still states its transactions in: a transaction of linkv shape
(`linkv.MCmp`/`linkv.MOp`, `TxnModel.lean`) as the builder holds it (`clientTxn`, `Client.lean`), its
facts (plain, read-only iff not writing, in the model, its size), the KV operation of a linkv input
(`MI`, `opIn`, over `[listFrom, listTo)`), and the update a call takes and the result it gives
(`callUpd`, `callRes`), which `CallsLaws.lean`'s `txn_Commit_st.law` is stated with.
txnwork's own call path is over its extended model (`Refine.lean`, `callPut`, ...), not this one.

(Until 2026-12-06 this file also held the old model's `GenIn` and input decoding (`decIn_txn`, ...),
gone with it: txnwork's `GenIn` is `Defs.lean`'s, `opRespsMsg_getElem` is `TxnResDefs.lean`'s.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Client
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnResDefs
public import Proof.go_etcd_io.etcd.client.v3.ReplyValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Proof.go_etcd_io.etcd.client.v3.ReadUpds
public import Proof.go_etcd_io.etcd.client.v3.PerTypeKVRest
public import Proof.go_etcd_io.etcd.client.v3.PerTypeLease
public import Proof.go_etcd_io.etcd.client.v3.ServerWatcher
public import Proof.go_etcd_io.etcd.client.v3.LeaseClient
public import Proof.go_etcd_io.etcd.client.v3.PerTypeAuth
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServerR
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Append
public import Spec.go_etcd_io.raft.v3.MemoryStorage__SetHardState
public import Spec.go_etcd_io.raft.v3.MemoryStorage__ApplySnapshot
public import Spec.go_etcd_io.raft.v3.MemoryStorage__Compact
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Lemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErr
public import Spec.sort.SortAnyLess
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadRaft
public import Proof.go_etcd_io.etcd.pkg.v3.wait.TimeListIfc
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LessorOk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.LessorDerive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerAllocOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyAllSnapLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RunAdapt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.AuthService
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerLeaseRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.QuotaLeaseLemmas
public import Proof.go_etcd_io.etcd.client.v3.KVServiceOn
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open go_etcd_io.etcd.server.v3.etcdserver mvcc
open client (srvStart srvStart_both kvRegs_range kvRegs_txn)

/-! ## Pure part -/

section pure
variable [GooseExts]

/-- A linkv input (`TxnModel.lean`'s `MIn`), at string keys and values. -/
abbrev MI := linkv.MIn GoString GoString

/-- The list's range `[listFrom, listTo)`. -/
abbrev listFrom : GoString := go!"k"
abbrev listTo : GoString := go!"l"

/-- **The KV operation of a linkv input**, its list over `[listFrom, listTo)`. -/
abbrev opIn (i : MI) : KVOp := linkv.opOf listFrom listTo i

/-- **A list selects the state's key-values of its range** (pure): no `More`. -/
theorem srvRangeOk_list (s kvs : List EtcdKv) (more : Bool)
    (h : txn.srvRangeOk (linkv.listOp listFrom listTo) s kvs more) :
    kvs = s.filter (fun v => inRange listFrom listTo v.key) ∧ more = false := by
  obtain ⟨L, hsort, hmore, hkvs⟩ := h
  have hpre : txn.srvPre (linkv.listOp listFrom listTo) s =
      s.filter (fun v => inRange listFrom listTo v.key) := by
    have hr : txn.kvRead false = id := by funext v; simp [txn.kvRead]
    unfold txn.srvPre
    simp [txn.rangeLimitOf, txn.rangeSortOrderOf, txn.hasRevFilters, mvcc.limitOf, mvcc.takeLimit, txn.fastKeysOnly,
      rangeIn, hr]
    apply List.filter_congr
    intro v _
    simp [kvFilterOk]
  have hord : (linkv.listOp listFrom listTo).effSortOrder = W64 0 := by
    simp [OpFull.effSortOrder]
  have hL : L = txn.srvPre (linkv.listOp listFrom listTo) s := by
    obtain ⟨-, -, -, h4⟩ := hsort
    exact h4 (by rw [hord]; decide) (by rw [hord]; decide)
  have hm : txn.srvMore (linkv.listOp listFrom listTo) L = false := by
    simp [txn.srvMore]
  refine ⟨?_, by rw [hmore, hm]⟩
  rw [hkvs]
  unfold txn.srvTrunc
  rw [hm, hL, hpre]
  have hid : txn.respKv (linkv.listOp listFrom listTo) = id := by funext v; simp [txn.respKv]
  simp [hid]

theorem txnNoZeroEnd_txnOf (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) : txnNoZeroEnd (linkv.txnOf cs t e) := by
  have hops : ∀ ops : List (linkv.MOp GoString GoString), txnOpsNoZeroEnd (ops.map linkv.tOpOf) := by
    intro ops
    induction ops with
    | nil => simp [txnOpsNoZeroEnd]
    | cons op ops ih =>
      simp only [List.map_cons, txnOpsNoZeroEnd]
      refine ⟨?_, ih⟩
      cases op <;> simp [linkv.tOpOf, txnOpNoZeroEnd, txn.rangeOpOf, txn.deleteOpOf, op_simps]
  refine ⟨?_, hops t, hops e⟩
  intro c hc
  simp only [linkv.txnOf, List.mem_map] at hc
  obtain ⟨c', -, rfl⟩ := hc
  cases c' <;> simp [linkv.cmpOf]


theorem txnReadonly_txnOf (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) :
    txn.txnReadonly (linkv.txnOf cs t e) = !(linkv.MIn.txn cs t e).isWrite := by
  have h : ∀ ops : List (linkv.MOp GoString GoString),
      (ops.map linkv.tOpOf).all txn.opIsGet = !ops.any linkv.MOp.isWrite := by
    intro ops
    induction ops with
    | nil => rfl
    | cons op ops ih =>
      simp only [List.map_cons, List.all_cons, List.any_cons, ih, Bool.not_or]
      cases op <;> rfl
  simp only [txn.txnReadonly, linkv.txnOf, List.all_append, h, linkv.MIn.isWrite, Bool.not_or]

theorem clientTxn_plain (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) : client.TxnModel.plain (clientTxn cs t e) := by
  refine ⟨fun op hop => ?_, fun op hop => ?_⟩ <;>
  · simp only [clientTxn, List.mem_map] at hop
    obtain ⟨m, -, rfl⟩ := hop
    cases m <;> trivial

theorem txnModelIn_txnOf (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) : client.txnModelIn (linkv.txnOf cs t e) := by
  intro o ho
  simp only [linkv.txnOf, List.mem_append, List.mem_map] at ho
  rcases ho with ⟨m, -, hm⟩ | ⟨m, -, hm⟩ <;>
  · cases m <;> simp only [linkv.tOpOf, reduceCtorEq, TxnOp.get.injEq] at hm
    subst hm
    refine ⟨rfl, ?_⟩
    simp [txn.cutEarly, OpFull.effSortOrder, txn.rangeOpOf, op_simps]

/-! ## The inputs' sizes (2026-10-31, `notes/invoke-size.md`, pass 4) -/

/-- The longest key or value of an input `Gen` returns (its strings are the workload's keys and
one-byte values): every request it makes fits a gRPC message. -/
abbrev inMax : Nat := 2 ^ 20

/-- A model operation's strings at most `N` bytes. -/
def mopBytesLe (N : Nat) : linkv.MOp GoString GoString → Prop
  | .get k => k.length ≤ N
  | .put k v => k.length ≤ N ∧ v.length ≤ N
  | .del k => k.length ≤ N

/-- A model comparison's strings at most `N` bytes. -/
def mcmpBytesLe (N : Nat) : linkv.MCmp GoString GoString → Prop
  | .val k v => k.length ≤ N ∧ v.length ≤ N
  | .ver k _ => k.length ≤ N
  | .mod k _ => k.length ≤ N

/-- A model input's strings at most `N` bytes. -/
def minBytesLe (N : Nat) : linkv.MIn GoString GoString → Prop
  | .get k => k.length ≤ N
  | .list => True
  | .put k v => k.length ≤ N ∧ v.length ≤ N
  | .del k => k.length ≤ N
  | .txn cs t e => (∀ c ∈ cs, mcmpBytesLe N c) ∧ ∀ o ∈ t ++ e, mopBytesLe N o

theorem nodes_tOpOf : ∀ l : List (linkv.MOp GoString GoString),
    (l.map fun o => (linkv.tOpOf o).nodes).sum = l.length
  | [] => rfl
  | o :: l => by
    rw [List.map_cons, List.sum_cons, nodes_tOpOf l, List.length_cons]
    cases o <;> simp [linkv.tOpOf, TxnOp.nodes] <;> omega

/-- **A transaction input's request fits**: at most five comparisons and operations, its strings
at most `inMax` bytes. -/
theorem txnSizeOk_txnOf (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) (hl : cs.length + t.length + e.length ≤ 5)
    (hb : minBytesLe inMax (.txn cs t e)) : txnSizeOk (linkv.txnOf cs t e) := by
  obtain ⟨hc, ho⟩ := hb
  refine txnSizeOk_of_bounds (N := inMax) (M := 5) ⟨?_, ?_, ?_⟩ ?_ (by decide)
  · intro c hc'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc'
    have := hc m hm
    cases m <;> simp_all [mcmpBytesLe, linkv.cmpOf, CmpModel.bytesLe]
  · intro o ho'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ho'
    have := ho m (List.mem_append_left _ hm)
    cases m <;> simp_all [mopBytesLe, linkv.tOpOf, TxnOp.bytesLe, txn.rangeOpOf, txn.deleteOpOf,
      op_simps]
  · intro o ho'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ho'
    have := ho m (List.mem_append_right _ hm)
    cases m <;> simp_all [mopBytesLe, linkv.tOpOf, TxnOp.bytesLe, txn.rangeOpOf, txn.deleteOpOf,
      op_simps]
  · simp only [TxnModel.nodes, linkv.txnOf, List.length_map, List.map_map]
    have h1 := nodes_tOpOf t
    have h2 := nodes_tOpOf e
    simp only [Function.comp_def] at h1 h2 ⊢
    omega

theorem txnServedLocally_txnOf (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) (hne : t ++ e ≠ []) :
    txn.txnServedLocally (linkv.txnOf cs t e) = false := by
  have h : ∀ ops : List (linkv.MOp GoString GoString), ops ≠ [] →
      (ops.map linkv.tOpOf).all txn.opIsSerGet = false := by
    intro ops hops
    cases ops with
    | nil => exact absurd rfl hops
    | cons op ops =>
      simp only [List.map_cons, List.all_cons, Bool.and_eq_false_iff]
      left
      cases op <;> simp [linkv.tOpOf, txn.opIsSerGet, txn.rangeOpOf, op_simps]
  refine txn.txnServedLocally_false ?_
  simp only [txn.txnSerializable, linkv.txnOf, List.all_append, Bool.and_eq_false_iff]
  cases t with
  | nil =>
    right
    exact h e (by simpa using hne)
  | cons a l => left; exact h _ (by simp)

theorem kvOpStep_txnOf_eq (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) (σ : KVState) :
    kvOpStep (opIn (.txn cs t e)) σ =
      σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs (linkv.txnOf cs t e)).2.1 := by
  simp only [opIn, linkv.opOf, kvOpStep]
  rw [if_pos ⟨by rw [linkv.txnOf_branch]; exact linkv.pathsIgnOk_tOpOf σ.kvs _,
    by rw [linkv.txnOf_branch]; exact txn.pathsLeaseOk_plain _ _ _ (linkv.opsPlain_tOpOf _)⟩]

theorem txnOf_branch' (cs : List (linkv.MCmp GoString GoString))
    (t e : List (linkv.MOp GoString GoString)) (b : Bool) :
    (linkv.txnOf cs t e).branch b = (if b then t else e).map linkv.tOpOf := by
  unfold linkv.txnOf TxnModel.branch
  cases b <;> rfl

end pure

/-! ## The updates -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The update a call of `i` takes** (see the file header): a write's, fired at most once; a
read's read update, or none. -/
def callUpd (γk : KVNames) (i : MI) (Q : KVState → IProp GF) : IProp GF :=
  if i.isWrite then kvOpAu1 γk (opIn i) Q
  else iprop(⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γk Q)

/-- **The result a call of `i` gives** at the state `σ` its update fired at. -/
def callRes (i : MI) (Q : KVState → IProp GF) (σ : KVState) : IProp GF :=
  if i.isWrite then Q σ else iprop(□ Q σ)

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
