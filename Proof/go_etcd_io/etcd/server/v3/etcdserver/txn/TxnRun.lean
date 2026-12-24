/-
The server's transaction, purely (txn unit 3): what `Txn` computes for a request denoting the
client model's `t : TxnModel` (`cache/v3/InvEtcdTxn.lean`). Lean-first; see `notes/decisions.md`,
"The server's txn", unit 3.

**The path** (`txnPath s t`, `compareToPath`): the verdicts of `t`'s comparisons and of the
comparisons of every nested transaction of the chosen branches, in pre-order, all evaluated at
the state `s` of the read transaction, before any operation runs (`opPath`, `opsPath`).
`newTxnResp`, `checkTxn` and `executeTxn` consume it: each nested transaction takes its own
path, `opPath s op`, of length one plus the number of transactions nested in it
(`txnPath_length`).

**The server's run** (`srvOp`, `srvOps`, `srvRunTxn`): the client's `applyTxnOp`/`runOps`, but
a nested transaction's branch is chosen by its verdict at the read state `s0` (the path), not at
the state the operations before it left: etcd evaluates every comparison first
(`compareToPath`), then runs the operations. The run returns the mvcc changes the operations
make (`List Change`: a put's `putChangeOf`, a delete's keys) rather than the state, so the write
transaction's pending changes are named; the state is `applyChanges r s` of them
(`srvOps_state`). The two runs agree when every nested transaction's verdict is the same at
`s0` and at the state it runs at (`OpsStable`, `srvRunTxn_runTxn`), in particular when there is
no nested transaction (`opsFlat`); they differ otherwise (`nonissues/etcd-txn-nested-compare-
snapshot.md`).

**The premises of a run** (`OpsOk`), of a writing transaction (a read-only one's gets may name revisions, `logRes`):
every get reads the transaction's state (revision `0`), with
a valid sort target and, if it sorts, a small selection
(`sortSmall`, `sortRangeResults`' premise); every put that needs the previous key-value
(`IgnoreValue`/`IgnoreLease`) finds it at the state it runs at, unless (`weak`) it was already
missing at `s0` (then `checkTxn` fails first): a delete earlier in the same transaction can
remove it, and `put` then indexes an empty `KVs` (`issues/etcd-txn-delete-then-ignore-put.md`).
`PathIgnOk` is what `checkTxn` establishes (every such put finds its key at `s0`), and with it the
weak premise is the strong one (`opsOk_strong`). `opsLeases` are the leases the path's puts name
(`checkLease` checks them).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.Write
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.txn.RangeModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace txn

open mvcc

/-! ## The path -/

mutual
/-- The verdicts of the nested transactions of `op` (itself first), in pre-order, at `s`. -/
def opPath (s : List EtcdKv) : TxnOp → List Bool
  | .txn cs ts es =>
    match cs.all (cmpHolds s) with
    | true => true :: opsPath s ts
    | false => false :: opsPath s es
  | .get _ => []
  | .put _ _ _ => []
  | .delete _ => []
  | .putKeep _ _ => []
  | .putIgnVal _ _ => []

/-- The verdicts of the nested transactions of `ops`, in order. -/
def opsPath (s : List EtcdKv) : List TxnOp → List Bool
  | [] => []
  | op :: ops => opPath s op ++ opsPath s ops
end

/-- The verdict of `t`'s comparisons at `s`. -/
abbrev txnOk (s : List EtcdKv) (t : TxnModel) : Bool := t.cmps.all (cmpHolds s)

/-- **`compareToPath`'s result**: the verdict of `t`, then the paths of the nested transactions
of the branch it chooses, in order; every comparison at `s`. -/
def txnPath (s : List EtcdKv) (t : TxnModel) : List Bool :=
  txnOk s t :: opsPath s (t.branch (txnOk s t))

/-- The number of transactions nested (at any depth) in the branch `t` chooses at `s`: what
`newTxnResp`, `checkTxn` and `executeTxn` return. -/
def nestedCount (s : List EtcdKv) (t : TxnModel) : Nat := (opsPath s (t.branch (txnOk s t))).length

/-- **The path's length** is one plus the number of nested transactions. -/
theorem txnPath_length (s : List EtcdKv) (t : TxnModel) :
    (txnPath s t).length = nestedCount s t + 1 := by
  simp [txnPath, nestedCount]

/-- A nested transaction's path is its own `txnPath`. -/
theorem opPath_txn (s : List EtcdKv) (cs : List CmpModel) (ts es : List TxnOp) :
    opPath s (.txn cs ts es) = txnPath s { cmps := cs, thenOps := ts, elseOps := es } := by
  unfold txnPath txnOk TxnModel.branch
  simp only [opPath]
  cases cs.all (cmpHolds s) <;> rfl

theorem opsPath_cons (s : List EtcdKv) (op : TxnOp) (ops : List TxnOp) :
    opsPath s (op :: ops) = opPath s op ++ opsPath s ops := by simp [opsPath]

/-- `opsPath` of the operations from the `i`-th on: the `i`-th's path, then the rest's. -/
theorem opsPath_drop (s : List EtcdKv) (ops : List TxnOp) (i : Nat) (op : TxnOp)
    (h : ops[i]? = some op) :
    opsPath s (ops.drop i) = opPath s op ++ opsPath s (ops.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 h).1]
  simp [opsPath_cons, (List.getElem?_eq_some_iff.1 h).2]

/-- `opsPath` of the first `i + 1` operations. -/
theorem opsPath_take_succ (s : List EtcdKv) (ops : List TxnOp) (i : Nat) (op : TxnOp)
    (h : ops[i]? = some op) :
    opsPath s (ops.take (i + 1)) = opsPath s (ops.take i) ++ opPath s op := by
  have hl : ops.take (i + 1) = ops.take i ++ [op] := by
    rw [List.take_add_one, h]; rfl
  rw [hl]
  generalize ops.take i = l
  induction l with
  | nil => simp [opsPath]
  | cons x l ih => simp [opsPath_cons, ih]

/-- A non-transaction operation has no path. -/
theorem opPath_nontxn (s : List EtcdKv) (op : TxnOp) (h : ∀ cs ts es, op ≠ .txn cs ts es) :
    opPath s op = [] := by
  cases op with
  | txn cs ts es => exact absurd rfl (h cs ts es)
  | _ => simp [opPath]

/-! ## The server's run -/

mutual
/-- **One operation of the server's run** at revision `r`, at the state `s`, the nested
transactions' verdicts taken at `s0`: the changes it makes and its result. -/
def srvOp (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) : TxnOp → List Change × TxnOpResult
  | .get o => ([], .range (rangeSel s o) (rangeIn s o).length)
  | .put k v l => ([.put k v l], .put)
  | .putKeep k v => ([.put k v (((findKey k s).map EtcdKv.lease).getD (W64 0))], .put)
  | .putIgnVal k l =>
    ([.put k (((findKey k s).map EtcdKv.value).getD [])
      (l.getD (((findKey k s).map EtcdKv.lease).getD (W64 0)))], .put)
  | .delete o => ((rangeIn s o).map (fun v => .del v.key), .delete (rangeIn s o).length)
  | .txn cs ts es =>
    match cs.all (cmpHolds s0) with
    | true => ((srvOps s0 r s ts).1, .txn true (srvOps s0 r s ts).2)
    | false => ((srvOps s0 r s es).1, .txn false (srvOps s0 r s es).2)

/-- The server's run of operations in order, each at the state the changes before it left. -/
def srvOps (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) : List TxnOp → List Change × List TxnOpResult
  | [] => ([], [])
  | op :: ops =>
    ((srvOp s0 r s op).1 ++ (srvOps s0 r (applyChanges r s (srvOp s0 r s op).1) ops).1,
      (srvOp s0 r s op).2 :: (srvOps s0 r (applyChanges r s (srvOp s0 r s op).1) ops).2)
end

/-- **A transaction's run changes each key at most once** at every (sorted) start state and revision (what
`checkIntervals` gives, `v3rpc.txnKeysNodup_of_check`): the lessor's window needs it (each lease item moves once per
entry, `txn.winOps_txn_of_nodup`). (Auth-lease S4 item 7b step 6; here, not in the server's `WorkloadDefs`, so that the
apply thread's `rqOk` can carry it.) -/
def txnKeysNodup (t : TxnModel) : Prop :=
  ∀ (s0 : List EtcdKv) (r : w64), s0.Pairwise etcdKvLess →
    ((srvOps s0 r s0 (t.branch (txnOk s0 t))).1.map Change.key).Nodup

/-- **The server's transaction** at revision `r` on the state `s`: the verdict, the changes of
the chosen branch's run (the write transaction's pending changes), its results. -/
def srvRunTxn (r : w64) (s : List EtcdKv) (t : TxnModel) :
    Bool × List Change × List TxnOpResult :=
  (txnOk s t, (srvOps s r s (t.branch (txnOk s t))).1, (srvOps s r s (t.branch (txnOk s t))).2)

theorem srvOps_nil (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) : srvOps s0 r s [] = ([], []) := by
  simp [srvOps]

theorem srvOps_cons (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (op : TxnOp) (ops : List TxnOp) :
    srvOps s0 r s (op :: ops) =
      ((srvOp s0 r s op).1 ++ (srvOps s0 r (applyChanges r s (srvOp s0 r s op).1) ops).1,
        (srvOp s0 r s op).2 :: (srvOps s0 r (applyChanges r s (srvOp s0 r s op).1) ops).2) := by
  simp [srvOps]

theorem srvOp_txn (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (cs : List CmpModel)
    (ts es : List TxnOp) :
    srvOp s0 r s (.txn cs ts es) =
      ((srvOps s0 r s (if cs.all (cmpHolds s0) then ts else es)).1,
        .txn (cs.all (cmpHolds s0)) (srvOps s0 r s (if cs.all (cmpHolds s0) then ts else es)).2) := by
  simp only [srvOp]
  cases cs.all (cmpHolds s0) <;> rfl

/-- The changes of a put, at the state `s`: the server's `putChangeOf`. -/
theorem srvOp_putTxnOp (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (o : OpFull) :
    srvOp s0 r s (putTxnOp o) = ([putChangeOf o (findKey o.key s)], .put) := by
  unfold putTxnOp putChangeOf putValOf putLeaseOf
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;> simp [srvOp]

/-- The changes of a delete, at the state `s`: the server's `delChanges`. -/
theorem srvOp_delete (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (o : OpFull) :
    srvOp s0 r s (.delete o) = (delChanges s o, .delete (rangeIn s o).length) := by
  simp [srvOp, delChanges]

/-- A delete's changes leave the state without its range (the client's filter). -/
theorem applyChanges_delChanges (r : w64) (s : List EtcdKv) (o : OpFull) :
    applyChanges r s (delChanges s o) = s.filter (fun v => !inRange o.key o.base.rangeEnd v.key) := by
  have hm : (rangeIn s o).map (fun v => Change.del v.key) =
      ((rangeIn s o).map EtcdKv.key).map Change.del := by
    rw [List.map_map]; rfl
  unfold delChanges
  rw [hm, rangeIn, applyChanges_dels_sel]

/-- **One operation's changes are the client's step** (`applyTxnOp`), for any operation but a
nested transaction. -/
theorem srvOp_state (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (op : TxnOp)
    (h : ∀ cs ts es, op ≠ .txn cs ts es) :
    applyChanges r s (srvOp s0 r s op).1 = (applyTxnOp r s op).1 ∧
      (srvOp s0 r s op).2 = (applyTxnOp r s op).2 := by
  cases op with
  | txn cs ts es => exact absurd rfl (h cs ts es)
  | get o => simp [srvOp, applyTxnOp, applyChanges]
  | put k v l => simp [srvOp, applyTxnOp, applyChanges, applyChange_put]
  | putKeep k v => simp [srvOp, applyTxnOp, applyChanges, applyChange_put, findKey]
  | putIgnVal k l => simp [srvOp, applyTxnOp, applyChanges, applyChange_put, findKey]
  | delete o =>
    refine ⟨?_, by simp [srvOp, applyTxnOp]⟩
    have := applyChanges_delChanges r s o
    unfold delChanges at this
    simp only [srvOp, applyTxnOp]
    exact this

/-! ## Agreement with the client model -/

mutual
/-- Every nested transaction of `op` (run at `s`) has the same verdict at `s0` as at the state
it runs at. -/
def OpStable (s0 : List EtcdKv) (r : w64) : List EtcdKv → TxnOp → Prop
  | s, .txn cs ts es =>
    cs.all (cmpHolds s0) = cs.all (cmpHolds s) ∧
    (match cs.all (cmpHolds s0) with
     | true => OpsStable s0 r s ts
     | false => OpsStable s0 r s es)
  | _, .get _ => True
  | _, .put _ _ _ => True
  | _, .delete _ => True
  | _, .putKeep _ _ => True
  | _, .putIgnVal _ _ => True

/-- `OpStable` of every operation, each at the state the ones before it left. -/
def OpsStable (s0 : List EtcdKv) (r : w64) : List EtcdKv → List TxnOp → Prop
  | _, [] => True
  | s, op :: ops => OpStable s0 r s op ∧ OpsStable s0 r (applyChanges r s (srvOp s0 r s op).1) ops
end

mutual
/-- **The server's run is the client's** where the nested verdicts are stable. -/
theorem srvOp_applyTxnOp (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), OpStable s0 r s op →
      applyChanges r s (srvOp s0 r s op).1 = (applyTxnOp r s op).1 ∧
        (srvOp s0 r s op).2 = (applyTxnOp r s op).2
  | s, .txn cs ts es, h => by
    obtain ⟨heq, hrest⟩ := h
    simp only [srvOp, applyTxnOp]
    rw [← heq]
    cases hc : cs.all (cmpHolds s0)
    · rw [hc] at hrest
      have := srvOps_runOps s0 r s es hrest
      exact ⟨this.1, by rw [this.2]⟩
    · rw [hc] at hrest
      have := srvOps_runOps s0 r s ts hrest
      exact ⟨this.1, by rw [this.2]⟩
  | s, .get o, _ => srvOp_state s0 r s (.get o) (by intros; simp)
  | s, .put k v l, _ => srvOp_state s0 r s (.put k v l) (by intros; simp)
  | s, .delete o, _ => srvOp_state s0 r s (.delete o) (by intros; simp)
  | s, .putKeep k v, _ => srvOp_state s0 r s (.putKeep k v) (by intros; simp)
  | s, .putIgnVal k l, _ => srvOp_state s0 r s (.putIgnVal k l) (by intros; simp)

theorem srvOps_runOps (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), OpsStable s0 r s ops →
      applyChanges r s (srvOps s0 r s ops).1 = (runOps r s ops).1 ∧
        (srvOps s0 r s ops).2 = (runOps r s ops).2
  | s, [], _ => by simp [srvOps, runOps, applyChanges]
  | s, op :: ops, h => by
    obtain ⟨h1, h2⟩ := h
    have e1 := srvOp_applyTxnOp s0 r s op h1
    have e2 := srvOps_runOps s0 r (applyChanges r s (srvOp s0 r s op).1) ops h2
    rw [e1.1] at e2
    simp only [srvOps, runOps, applyChanges_append]
    rw [e1.1, e2.1, e2.2, e1.2]
    exact ⟨rfl, rfl⟩
end

/-- **The server's transaction is the client model's `runTxn`** when the nested verdicts are
stable: same verdict, the changes give the client's state, same results. -/
theorem srvRunTxn_runTxn (r : w64) (s : List EtcdKv) (t : TxnModel)
    (h : OpsStable s r s (t.branch (txnOk s t))) :
    (srvRunTxn r s t).1 = (runTxn r s t).1 ∧
      applyChanges r s (srvRunTxn r s t).2.1 = (runTxn r s t).2.1 ∧
      (srvRunTxn r s t).2.2 = (runTxn r s t).2.2 := by
  have := srvOps_runOps s r s _ h
  exact ⟨rfl, this.1, this.2⟩

/-- The operations have no nested transaction. -/
def opsFlat (ops : List TxnOp) : Prop := ∀ op ∈ ops, ∀ cs ts es, op ≠ .txn cs ts es

/-- Without nested transactions, the verdicts are trivially stable. -/
theorem opsStable_flat (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), opsFlat ops → OpsStable s0 r s ops
  | _, [], _ => by simp [OpsStable]
  | s, op :: ops, h => by
    refine ⟨?_, opsStable_flat s0 r _ ops (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    have hop := h op List.mem_cons_self
    cases op with
    | txn cs ts es => exact absurd rfl (hop cs ts es)
    | _ => simp [OpStable]

/-! ## The premises of a run -/

/-- A sorted selection is small and safe to sort (`sortRangeResults`' premise, at the state read;
strict M1, 2026-11-05: over the API's `kvSortOk`, the draft's `sortSmallA`; from a range's
`stateOk`, `srvPre_stateOk`). -/
def sortSmall (o : OpFull) (s : List EtcdKv) : Prop :=
  (o.effSortOrder = W64 1 ∨ o.effSortOrder = W64 2) →
    (srvPre o s).length ≤ 2 ^ 62 ∧ ∀ v ∈ srvPre o s, mvcc.api.kvSortOk v

/-- **A get in a transaction** reads the transaction's state (revision `0`, as the client's
`txnOpOf`), with a valid sort target. (Its sorted selection is
small at the state it reads, `sortSmall`: until D19c, 2026-10-18, a premise here; since strict M1,
2026-11-05, `executeRange` derives it from its range's `stateOk`, `srvPre_stateOk`.) The state `s` is unused, kept for the shape of
`OpOk`. -/
def GetOk (_s : List EtcdKv) (o : OpFull) : Prop :=
  o.base.rev = W64 0 ∧ validSortTarget o

/-- A put that needs the previous key-value finds it at `s`, or (`weak`) did not at `s0`. -/
def IgnOk (weak : Bool) (s0 s : List EtcdKv) (k : GoString) : Prop :=
  (findKey k s).isSome ∨ (weak = true ∧ findKey k s0 = none)

mutual
/-- **The premises of one operation of the run** at `s` (see the module docstring). -/
def OpOk (weak : Bool) (s0 : List EtcdKv) (r : w64) : List EtcdKv → TxnOp → Prop
  | s, .get o => GetOk s o
  | _, .put _ _ _ => True
  | _, .delete _ => True
  | s, .putKeep k _ => IgnOk weak s0 s k
  | s, .putIgnVal k _ => IgnOk weak s0 s k
  | s, .txn cs ts es =>
    match cs.all (cmpHolds s0) with
    | true => OpsOk weak s0 r s ts
    | false => OpsOk weak s0 r s es

/-- The premises of every operation, each at the state the ones before it left. -/
def OpsOk (weak : Bool) (s0 : List EtcdKv) (r : w64) : List EtcdKv → List TxnOp → Prop
  | _, [] => True
  | s, op :: ops => OpOk weak s0 r s op ∧ OpsOk weak s0 r (applyChanges r s (srvOp s0 r s op).1) ops
end

mutual
/-- Every put of `op`'s path that needs the previous key-value finds it at `s0` (what `checkTxn`
checks). -/
def PathIgnOk (s0 : List EtcdKv) : TxnOp → Prop
  | .putKeep k _ => (findKey k s0).isSome
  | .putIgnVal k _ => (findKey k s0).isSome
  | .txn cs ts es =>
    match cs.all (cmpHolds s0) with
    | true => PathsIgnOk s0 ts
    | false => PathsIgnOk s0 es
  | .get _ => True
  | .put _ _ _ => True
  | .delete _ => True

def PathsIgnOk (s0 : List EtcdKv) : List TxnOp → Prop
  | [] => True
  | op :: ops => PathIgnOk s0 op ∧ PathsIgnOk s0 ops
end

mutual
/-- Every put of `op`'s path names no lease or a live one of `L` (what `checkTxn` checks, unit
T3, 2026-10-24). -/
def PathLeaseOk (s0 : List EtcdKv) (L : List w64) : TxnOp → Prop
  | .put _ _ l => l = W64 0 ∨ l ∈ L
  | .putIgnVal _ (some l) => l = W64 0 ∨ l ∈ L
  | .putIgnVal _ none => True
  | .putKeep _ _ => True
  | .txn cs ts es =>
    match cs.all (cmpHolds s0) with
    | true => PathsLeaseOk s0 L ts
    | false => PathsLeaseOk s0 L es
  | .get _ => True
  | .delete _ => True

def PathsLeaseOk (s0 : List EtcdKv) (L : List w64) : List TxnOp → Prop
  | [] => True
  | op :: ops => PathLeaseOk s0 L op ∧ PathsLeaseOk s0 L ops
end

mutual
theorem opOk_strong (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (op : TxnOp), OpOk true s0 r s op → PathIgnOk s0 op → OpOk false s0 r s op
  | s, .txn cs ts es, h, hp => by
    simp only [OpOk, PathIgnOk] at h hp ⊢
    cases hc : cs.all (cmpHolds s0)
    · rw [hc] at h hp; exact opsOk_strong s0 r s es h hp
    · rw [hc] at h hp; exact opsOk_strong s0 r s ts h hp
  | s, .putKeep k v, h, hp => by
    simp only [OpOk, IgnOk, PathIgnOk] at h hp ⊢
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    · rw [h] at hp; cases hp
  | s, .putIgnVal k l, h, hp => by
    simp only [OpOk, IgnOk, PathIgnOk] at h hp ⊢
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    · rw [h] at hp; cases hp
  | s, .get o, h, _ => h
  | s, .put k v l, h, _ => h
  | s, .delete o, h, _ => h

/-- **With `checkTxn`'s check, the weak premise is the strong one.** -/
theorem opsOk_strong (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), OpsOk true s0 r s ops → PathsIgnOk s0 ops →
      OpsOk false s0 r s ops
  | _, [], _, _ => by simp [OpsOk]
  | s, op :: ops, h, hp => by
    simp only [OpsOk, PathsIgnOk] at h hp ⊢
    exact ⟨opOk_strong s0 r s op h.1 hp.1, opsOk_strong s0 r _ ops h.2 hp.2⟩
end

theorem opsOk_drop (weak : Bool) (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) (ops : List TxnOp)
    (i : Nat) (op : TxnOp) (h : ops[i]? = some op) :
    OpsOk weak s0 r s (ops.drop i) ↔
      OpOk weak s0 r s op ∧ OpsOk weak s0 r (applyChanges r s (srvOp s0 r s op).1) (ops.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 h).1, (List.getElem?_eq_some_iff.1 h).2]
  simp [OpsOk]

theorem pathsIgnOk_append (s0 : List EtcdKv) :
    ∀ (a b : List TxnOp), PathsIgnOk s0 (a ++ b) ↔ PathsIgnOk s0 a ∧ PathsIgnOk s0 b
  | [], b => by simp [PathsIgnOk]
  | x :: a, b => by
    simp only [List.cons_append, PathsIgnOk]
    rw [pathsIgnOk_append s0 a b]
    exact and_assoc.symm

mutual
/-- The leases `op`'s path's puts name (`checkLease` checks them): a put's, an `IgnoreValue`
put's unless it also ignores the lease. -/
def opLeases (s0 : List EtcdKv) : TxnOp → List w64
  | .put _ _ l => [l]
  | .putIgnVal _ l => l.toList
  | .txn cs ts es =>
    match cs.all (cmpHolds s0) with
    | true => opsLeases s0 ts
    | false => opsLeases s0 es
  | .get _ => []
  | .delete _ => []
  | .putKeep _ _ => []

def opsLeases (s0 : List EtcdKv) : List TxnOp → List w64
  | [] => []
  | op :: ops => opLeases s0 op ++ opsLeases s0 ops
end

theorem opsLeases_append (s0 : List EtcdKv) :
    ∀ (a b : List TxnOp), opsLeases s0 (a ++ b) = opsLeases s0 a ++ opsLeases s0 b
  | [], b => by simp [opsLeases]
  | x :: a, b => by simp [opsLeases, opsLeases_append s0 a b]

/-- The lease a put of the path writes at `s`: one it names, or (`IgnoreLease`) the previous
key-value's. -/
theorem putLeaseOf_mem (s0 : List EtcdKv) (o : OpFull) (s : List EtcdKv) :
    putLeaseOf o (findKey o.key s) ∈ opLeases s0 (putTxnOp o) ∨
      (o.ignoreLease = true ∧ putLeaseOf o (findKey o.key s) =
        ((findKey o.key s).map EtcdKv.lease).getD (W64 0)) := by
  unfold putLeaseOf putTxnOp
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;> simp [opLeases]

/-! ## Read-only and serializable requests -/

/-- An operation is a get. -/
def opIsGet : TxnOp → Bool
  | .get _ => true
  | _ => false

/-- An operation is a serializable get. -/
def opIsSerGet : TxnOp → Bool
  | .get o => o.base.serializable
  | _ => false

/-- **`IsTxnReadonly`**: every operation of both branches is a get (a nested transaction is
not). -/
def txnReadonly (t : TxnModel) : Bool := (t.thenOps ++ t.elseOps).all opIsGet

/-- Every operation of both branches is a serializable get: also of a transaction without operations, which
`IsTxnSerializable` does not count (`txnServedLocally`). -/
def txnSerializable (t : TxnModel) : Bool := (t.thenOps ++ t.elseOps).all opIsSerGet

/-- **`IsTxnSerializable`** (the fork's `35bf587b6`): the transaction has an operation, and every
operation of both branches is a serializable get (the client's "not linearizable":
`servedLocally_linearizable`); a transaction without operations (compare-only) is served linearizably,
through the read index. -/
def txnServedLocally (t : TxnModel) : Bool := !(t.thenOps ++ t.elseOps).isEmpty && txnSerializable t

/-- A transaction with an operation that is not a serializable get is not served locally. -/
theorem txnServedLocally_false {t : TxnModel} (h : txnSerializable t = false) : txnServedLocally t = false := by
  rw [txnServedLocally, h, Bool.and_false]

/-- **The gets of a transaction are within the model** (pure; the premise of `Txn` at a reader,
the server's read-only transaction: 2026-10-12, the request path's unit 3b): the sort target of every get of
either branch is valid (what the gRPC layer's `checkRangeRequest` checks). (Until 2026-12-24 also: it reads the
transaction's revision, `0`; now a read-only transaction's gets may name revisions, `logRes`.) The apply thread's
`Txn` has its premises through `TxnPreA`. -/
def txnGetsOk (t : TxnModel) : Prop :=
  ∀ o : OpFull, TxnOp.get o ∈ t.thenOps ++ t.elseOps → validSortTarget o

theorem opIsSerGet_linearizable (op : TxnOp) : opIsSerGet op = !op.linearizable := by
  cases op <;> simp [opIsSerGet, TxnOp.linearizable]

theorem all_serGet (l : List TxnOp) : l.all opIsSerGet = !l.any TxnOp.linearizable := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [opIsSerGet_linearizable, ih]

/-- **`IsTxnSerializable` is the client's "not linearizable"** (`TxnModel.linearizable`). -/
theorem servedLocally_linearizable (t : TxnModel) : txnServedLocally t = !t.linearizable := by
  unfold txnServedLocally txnSerializable TxnModel.linearizable
  rw [all_serGet, Bool.not_or]

/-- The chosen branch of a read-only transaction has only gets. -/
theorem readonly_branch (t : TxnModel) (h : txnReadonly t = true) (ok : Bool) :
    ∀ op ∈ t.branch ok, opIsGet op = true := by
  intro op hop
  unfold txnReadonly at h
  rw [List.all_eq_true] at h
  apply h
  unfold TxnModel.branch at hop
  cases ok <;> simp_all

/-! ## A read-only transaction's results, its gets at their revisions (2026-12-24)

`srvRunTxn` answers every get from the transaction's state (revision `0`). A read-only transaction's gets may
name a revision (`clientv3.WithRev`): each is answered from the store at it (`executeRange`), after `checkTxn`
checked that the store has it (`checkRange`). `runRes` is the results of any transaction: those of the run, but a
read-only one's gets each at its own revision. They are the run's where no get names one (`runRes_latest`). -/

/-- **The key-values a read at revision `rev` reads of `log`**: those of revision `rev`, or (`rev ≤ 0`) the
latest. -/
def logRead (log : Log) (rev : w64) : List EtcdKv :=
  if sint.Z rev ≤ 0 then stateAfter log else stateAt log (sint.nat rev)

/-- A get's result, its key-values those `H` gives its revision (another operation has none: a read-only
transaction has only gets). -/
def getRes (H : w64 → List EtcdKv) : TxnOp → TxnOpResult
  | .get o => .range (rangeSel (H o.base.rev) o) (rangeIn (H o.base.rev) o).length
  | _ => .put

/-- **The results of the transaction `t`** at the state `s`, in a history whose key-values at a revision asked are
`H`'s: a read-only `t`'s gets each at its own revision; a writing one's the run's (`srvRunTxn`). -/
def runRes (H : w64 → List EtcdKv) (r : w64) (s : List EtcdKv) (t : TxnModel) : List TxnOpResult :=
  if txnReadonly t then (t.branch (txnOk s t)).map (getRes H) else (srvRunTxn r s t).2.2

/-- `runRes` of a committed log. -/
def logRes (log : Log) (t : TxnModel) : List TxnOpResult :=
  runRes (logRead log) (W64 (log.length : Int)) (stateAfter log) t

/-- **Every get of `ops` reads a revision at most `n`** (`checkRange`: `ErrFutureRev` otherwise). -/
def getsRevLe (n : Int) (ops : List TxnOp) : Prop :=
  ∀ o : OpFull, TxnOp.get o ∈ ops → sint.Z o.base.rev ≤ n

/-- **Every get of `ops` reads a revision the store has** (what `checkTxn` checks, `checkRange`): at most the
current one, `n`, and one it names not below the compaction revision `crev`. -/
def getsRevIn (crev n : Int) (ops : List TxnOp) : Prop :=
  ∀ o : OpFull, TxnOp.get o ∈ ops →
    sint.Z o.base.rev ≤ n ∧ (0 < sint.Z o.base.rev → crev ≤ sint.Z o.base.rev)

/-- **The results `executeTxn` leaves** for `ops`: over the read-only wrapper (`ro`) each get at its own revision
(`H`), over a write transaction the run's (`srvOps`). -/
def execRes (ro : Bool) (H : w64 → List EtcdKv) (s0 : List EtcdKv) (r : w64) (s : List EtcdKv)
    (ops : List TxnOp) : List TxnOpResult :=
  if ro then ops.map (getRes H) else (srvOps s0 r s ops).2

theorem execRes_false (H : w64 → List EtcdKv) (s0 : List EtcdKv) (r : w64) (s : List EtcdKv)
    (ops : List TxnOp) : execRes false H s0 r s ops = (srvOps s0 r s ops).2 := rfl

/-- Gets run at `s` read `s`, whatever revisions they name. -/
theorem srvOps_gets_res (s0 : List EtcdKv) (r : w64) (s : List EtcdKv) :
    ∀ ops : List TxnOp, (∀ op ∈ ops, opIsGet op = true) →
      (srvOps s0 r s ops).2 = ops.map (getRes fun _ => s)
  | [], _ => by simp [srvOps]
  | op :: ops, h => by
    have hop := h op List.mem_cons_self
    have ih := srvOps_gets_res s0 r s ops (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases op with
    | get o => simp [srvOps, srvOp, applyChanges, getRes, ih]
    | _ => simp [opIsGet] at hop

/-- **Gets of the latest revision are the run's**: `runRes` is `srvRunTxn`'s results if every get of the branch
taken by a read-only transaction names no revision. -/
theorem runRes_latest (H : w64 → List EtcdKv) (r : w64) (s : List EtcdKv) (t : TxnModel)
    (hH : ∀ rev : w64, sint.Z rev ≤ 0 → H rev = s)
    (h : txnReadonly t = true → getsRevLe 0 (t.branch (txnOk s t))) :
    runRes H r s t = (srvRunTxn r s t).2.2 := by
  unfold runRes
  split
  · rename_i hro
    unfold srvRunTxn
    simp only
    rw [srvOps_gets_res s r s _ (readonly_branch t hro _)]
    apply List.map_congr_left
    intro op hop
    have hg := readonly_branch t hro _ op hop
    cases op with
    | get o => simp only [getRes]; rw [hH _ (h hro o hop)]
    | _ => simp [opIsGet] at hg
  · rfl

/-- `runRes` depends on the history at the revisions the gets of the branch taken name. -/
theorem runRes_congr (H H' : w64 → List EtcdKv) (r : w64) (s : List EtcdKv) (t : TxnModel)
    (h : ∀ o : OpFull, TxnOp.get o ∈ t.branch (txnOk s t) → H o.base.rev = H' o.base.rev) :
    runRes H r s t = runRes H' r s t := by
  unfold runRes
  split
  · apply List.map_congr_left
    intro op hop
    cases op with
    | get o => simp only [getRes]; rw [h o hop]
    | _ => rfl
  · rfl

/-- The gets of a run within its premises (`OpsOk`) name no revision and have valid sort targets. -/
theorem opsOk_gets_latest (w : Bool) (s0 : List EtcdKv) (r : w64) :
    ∀ (s : List EtcdKv) (ops : List TxnOp), OpsOk w s0 r s ops →
      ∀ o : OpFull, TxnOp.get o ∈ ops → o.base.rev = W64 0 ∧ validSortTarget o
  | _, [], _, _, ho => by cases ho
  | s, op :: ops, h, o, ho => by
    simp only [OpsOk] at h
    rcases List.mem_cons.1 ho with rfl | ho
    · simpa only [OpOk, GetOk] using h.1
    · exact opsOk_gets_latest w s0 r _ ops h.2 o ho

theorem logRes_latest (log : Log) (t : TxnModel)
    (h : txnReadonly t = true → getsRevLe 0 (t.branch (txnOk (stateAfter log) t))) :
    logRes log t = (srvRunTxn (W64 (log.length : Int)) (stateAfter log) t).2.2 :=
  runRes_latest _ _ _ t (fun _ hr => if_pos hr) h

/-! ## Plain transactions (2026-10-15, unit T2)

A transaction whose `checkTxn` is a function of the state: every get of either branch, nested
ones included, reads the transaction's revision (`0`: `checkRange` passes), and every put names
the lease `0` and keeps no lease (no `IgnoreLease`: the model's `putKeep`/`putIgnVal _ none`
drop the request's `Lease` field, which `checkPut` still looks up; a lease's lookup is an
oracle of the model). For such a transaction `checkTxn` fails exactly when a put of the path
that needs the previous key-value does not find it (`PathsIgnOk`). -/

mutual
/-- A plain operation (see the section header). -/
def opPlain : TxnOp → Prop
  | .get o => o.base.rev = W64 0
  | .put _ _ l => l = W64 0
  | .putIgnVal _ l => l = some (W64 0)
  | .putKeep _ _ => False
  | .delete _ => True
  | .txn _ ts es => opsPlain ts ∧ opsPlain es

/-- Every operation plain. -/
def opsPlain : List TxnOp → Prop
  | [] => True
  | op :: ops => opPlain op ∧ opsPlain ops
end

/-- **A plain transaction**: both branches plain (see the section header). -/
def txnPlain (t : TxnModel) : Prop := opsPlain t.thenOps ∧ opsPlain t.elseOps

theorem opsPlain_get : ∀ (ops : List TxnOp) (i : Nat) (op : TxnOp), ops[i]? = some op →
    opsPlain ops → opPlain op
  | [], _, _, h, _ => by simp at h
  | x :: ops, 0, op, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hp.1
  | x :: ops, i + 1, op, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    exact opsPlain_get ops i op h hp.2

theorem txnPlain_branch (t : TxnModel) (b : Bool) (h : txnPlain t) : opsPlain (t.branch b) := by
  unfold TxnModel.branch; cases b
  · exact h.2
  · exact h.1

mutual
/-- A plain operation's path names no lease (unit T3). -/
theorem pathLeaseOk_plain (s0 : List EtcdKv) (L : List w64) :
    ∀ op : TxnOp, opPlain op → PathLeaseOk s0 L op
  | .get _, _ => by simp [PathLeaseOk]
  | .put _ _ _, h => by simp only [opPlain] at h; simp [PathLeaseOk, h]
  | .putIgnVal _ _, h => by simp only [opPlain] at h; subst h; simp [PathLeaseOk]
  | .putKeep _ _, h => by simp [opPlain] at h
  | .delete _, _ => by simp [PathLeaseOk]
  | .txn cs ts es, h => by
    simp only [opPlain] at h
    simp only [PathLeaseOk]
    split
    · exact pathsLeaseOk_plain s0 L ts h.1
    · exact pathsLeaseOk_plain s0 L es h.2

theorem pathsLeaseOk_plain (s0 : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp, opsPlain ops → PathsLeaseOk s0 L ops
  | [], _ => by simp [PathsLeaseOk]
  | op :: ops, h => ⟨pathLeaseOk_plain s0 L op h.1, pathsLeaseOk_plain s0 L ops h.2⟩
end

theorem pathsIgnOk_get (s0 : List EtcdKv) : ∀ (ops : List TxnOp) (i : Nat) (op : TxnOp),
    ops[i]? = some op → PathsIgnOk s0 ops → PathIgnOk s0 op
  | [], _, _, h, _ => by simp at h
  | x :: ops, 0, op, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hp.1
  | x :: ops, i + 1, op, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    exact pathsIgnOk_get s0 ops i op h hp.2

/-- A plain put's request names the lease `0`. -/
theorem putTxnOp_plain_lease (o : OpFull) (h : opPlain (putTxnOp o)) : o.leaseID = W64 0 := by
  unfold putTxnOp at h
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;> simp_all [opPlain]

/-- A put of the path that needs the previous key-value finds it at `s0`. -/
theorem putTxnOp_ign_isSome (s0 : List EtcdKv) (o : OpFull) (h : PathIgnOk s0 (putTxnOp o))
    (hn : needsPrev o = true) : (findKey o.key s0).isSome := by
  unfold putTxnOp at h
  unfold needsPrev at hn
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;> simp_all [PathIgnOk]

/-! ## Plain transactions with keep-lease puts (kvscw P5, #84, 2026-12-06)

`txnPlain` but for `IgnoreLease`: a put may also keep the key's lease (`putKeep`, `putIgnVal _ none`).
The model's operations forget the request's `Lease` field, which `checkPut` still looks up
(`checkLease`, skipped only at `0`); the request's predicate `requestOpIs` says it is `0` under
`IgnoreLease` (`putWireOk`: `checkPutRequest`'s `ErrGRPCLeaseProvided`, `api/v3rpc/key.go:189`), so the
lookup is skipped and `checkTxn` is still a function of the state. What the deployments that never
enable auth admit (`KVNames.au = false`, coordinator-E's ruling (ii), #84 7461283247); `txnPlain`, what
the auth-on texts admit, is unchanged. -/

mutual
/-- A plain operation, or a put keeping the key's lease (see the section header). -/
def opPlainK : TxnOp → Prop
  | .get o => o.base.rev = W64 0
  | .put _ _ l => l = W64 0
  | .putIgnVal _ l => l = some (W64 0) ∨ l = none
  | .putKeep _ _ => True
  | .delete _ => True
  | .txn _ ts es => opsPlainK ts ∧ opsPlainK es

/-- Every operation `opPlainK`. -/
def opsPlainK : List TxnOp → Prop
  | [] => True
  | op :: ops => opPlainK op ∧ opsPlainK ops
end

/-- **A plain transaction, keep-lease puts admitted** (see the section header). -/
def txnPlainK (t : TxnModel) : Prop := opsPlainK t.thenOps ∧ opsPlainK t.elseOps

mutual
theorem opPlainK_of_plain : ∀ op : TxnOp, opPlain op → opPlainK op
  | .get _, h => h
  | .put _ _ _, h => h
  | .putIgnVal _ _, h => Or.inl h
  | .putKeep _ _, _ => trivial
  | .delete _, _ => trivial
  | .txn _ ts es, h => ⟨opsPlainK_of_plain ts h.1, opsPlainK_of_plain es h.2⟩

theorem opsPlainK_of_plain : ∀ ops : List TxnOp, opsPlain ops → opsPlainK ops
  | [], _ => trivial
  | op :: ops, h => ⟨opPlainK_of_plain op h.1, opsPlainK_of_plain ops h.2⟩
end

/-- A plain transaction is one with keep-lease puts admitted. -/
theorem txnPlainK_of_plain (t : TxnModel) (h : txnPlain t) : txnPlainK t :=
  ⟨opsPlainK_of_plain _ h.1, opsPlainK_of_plain _ h.2⟩

theorem opsPlainK_get : ∀ (ops : List TxnOp) (i : Nat) (op : TxnOp), ops[i]? = some op →
    opsPlainK ops → opPlainK op
  | [], _, _, h, _ => by simp at h
  | x :: ops, 0, op, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hp.1
  | x :: ops, i + 1, op, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    exact opsPlainK_get ops i op h hp.2

theorem txnPlainK_branch (t : TxnModel) (b : Bool) (h : txnPlainK t) : opsPlainK (t.branch b) := by
  unfold TxnModel.branch; cases b
  · exact h.2
  · exact h.1

mutual
/-- An `opPlainK` operation's path names no lease (a kept lease is not checked: `PathLeaseOk`). -/
theorem pathLeaseOk_plainK (s0 : List EtcdKv) (L : List w64) :
    ∀ op : TxnOp, opPlainK op → PathLeaseOk s0 L op
  | .get _, _ => by simp [PathLeaseOk]
  | .put _ _ _, h => by simp only [opPlainK] at h; simp [PathLeaseOk, h]
  | .putIgnVal _ _, h => by
    simp only [opPlainK] at h; rcases h with h | h <;> subst h <;> simp [PathLeaseOk]
  | .putKeep _ _, _ => by simp [PathLeaseOk]
  | .delete _, _ => by simp [PathLeaseOk]
  | .txn cs ts es, h => by
    simp only [opPlainK] at h
    simp only [PathLeaseOk]
    split
    · exact pathsLeaseOk_plainK s0 L ts h.1
    · exact pathsLeaseOk_plainK s0 L es h.2

theorem pathsLeaseOk_plainK (s0 : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp, opsPlainK ops → PathsLeaseOk s0 L ops
  | [], _ => by simp [PathsLeaseOk]
  | op :: ops, h => ⟨pathLeaseOk_plainK s0 L op h.1, pathsLeaseOk_plainK s0 L ops h.2⟩
end

/-- An `opPlainK` put's request names the lease `0` (an `IgnoreLease` one by `hz`, `checkPutRequest`'s). -/
theorem putTxnOp_plainK_lease (o : OpFull) (hz : o.ignoreLease = true → o.leaseID = W64 0)
    (h : opPlainK (putTxnOp o)) : o.leaseID = W64 0 := by
  unfold putTxnOp at h
  cases hv : o.ignoreValue <;> cases hl : o.ignoreLease <;> simp_all [opPlainK]

/-! ## Leased transactions (unit T3, L3b, 2026-10-26)

A plain transaction but for its puts' leases: every get reads the transaction's revision, every put
names a lease of its own (any) or (kvscw P5, 2026-12-06) keeps the key's (`IgnoreLease`, the request's
lease `0`: `requestOpIs`'s `putWireOk`). For such a transaction `checkTxn` fails exactly when a put of
the path does not find the previous key-value it needs or names a lease that is not live
(`PathsIgnOk`, `PathsLeaseOk`). Until P5 a put could not keep its lease here; that narrower reading
is `txnLeased ∧ txnNoKeep` (`txnPlainL`, the auth-on texts'). -/

mutual
/-- A leased operation (see the section header). -/
def opLeased : TxnOp → Prop
  | .get o => o.base.rev = W64 0
  | .put _ _ _ => True
  | .putIgnVal _ _ => True
  | .putKeep _ _ => True
  | .delete _ => True
  | .txn _ ts es => opsLeased ts ∧ opsLeased es

/-- Every operation leased. -/
def opsLeased : List TxnOp → Prop
  | [] => True
  | op :: ops => opLeased op ∧ opsLeased ops
end

/-- **A leased transaction**: both branches leased. -/
def txnLeased (t : TxnModel) : Prop := opsLeased t.thenOps ∧ opsLeased t.elseOps

mutual
theorem opLeased_of_plain : ∀ op : TxnOp, opPlain op → opLeased op
  | .get _, h => h
  | .put _ _ _, _ => trivial
  | .putIgnVal _ _, _ => trivial
  | .putKeep _ _, _ => trivial
  | .delete _, _ => trivial
  | .txn _ ts es, h => ⟨opsLeased_of_plain ts h.1, opsLeased_of_plain es h.2⟩

theorem opsLeased_of_plain : ∀ ops : List TxnOp, opsPlain ops → opsLeased ops
  | [], _ => trivial
  | op :: ops, h => ⟨opLeased_of_plain op h.1, opsLeased_of_plain ops h.2⟩
end

theorem txnLeased_of_plain (t : TxnModel) (h : txnPlain t) : txnLeased t :=
  ⟨opsLeased_of_plain _ h.1, opsLeased_of_plain _ h.2⟩

mutual
theorem opLeased_of_plainK : ∀ op : TxnOp, opPlainK op → opLeased op
  | .get _, h => h
  | .put _ _ _, _ => trivial
  | .putIgnVal _ _, _ => trivial
  | .putKeep _ _, _ => trivial
  | .delete _, _ => trivial
  | .txn _ ts es, h => ⟨opsLeased_of_plainK ts h.1, opsLeased_of_plainK es h.2⟩

theorem opsLeased_of_plainK : ∀ ops : List TxnOp, opsPlainK ops → opsLeased ops
  | [], _ => trivial
  | op :: ops, h => ⟨opLeased_of_plainK op h.1, opsLeased_of_plainK ops h.2⟩
end

/-- A transaction plain but for keep-lease puts is leased. -/
theorem txnLeased_of_plainK (t : TxnModel) (h : txnPlainK t) : txnLeased t :=
  ⟨opsLeased_of_plainK _ h.1, opsLeased_of_plainK _ h.2⟩

mutual
/-- **An operation keeps no lease** (kvscw P5): no `IgnoreLease` put at any depth (`putKeep`,
`putIgnVal _ none`). What `opLeased` meant of a put until P5 (`txnPlainL`). -/
def opNoKeep : TxnOp → Prop
  | .putIgnVal _ l => l.isSome
  | .putKeep _ _ => False
  | .txn _ ts es => opsNoKeep ts ∧ opsNoKeep es
  | _ => True

/-- Every operation `opNoKeep`. -/
def opsNoKeep : List TxnOp → Prop
  | [] => True
  | op :: ops => opNoKeep op ∧ opsNoKeep ops
end

/-- **A transaction keeps no lease** (see `opNoKeep`). -/
def txnNoKeep (t : TxnModel) : Prop := opsNoKeep t.thenOps ∧ opsNoKeep t.elseOps

mutual
theorem opNoKeep_of_plain : ∀ op : TxnOp, opPlain op → opNoKeep op
  | .get _, _ => by simp [opNoKeep]
  | .put _ _ _, _ => by simp [opNoKeep]
  | .putIgnVal _ _, h => by simp only [opPlain] at h; subst h; simp [opNoKeep]
  | .putKeep _ _, h => h
  | .delete _, _ => by simp [opNoKeep]
  | .txn _ ts es, h => ⟨opsNoKeep_of_plain ts h.1, opsNoKeep_of_plain es h.2⟩

theorem opsNoKeep_of_plain : ∀ ops : List TxnOp, opsPlain ops → opsNoKeep ops
  | [], _ => trivial
  | op :: ops, h => ⟨opNoKeep_of_plain op h.1, opsNoKeep_of_plain ops h.2⟩
end

/-- A plain transaction keeps no lease. -/
theorem txnNoKeep_of_plain (t : TxnModel) (h : txnPlain t) : txnNoKeep t :=
  ⟨opsNoKeep_of_plain _ h.1, opsNoKeep_of_plain _ h.2⟩

mutual
/-- **`opPlain` is `opPlainK` keeping no lease.** -/
theorem opPlain_of_plainK : ∀ op : TxnOp, opPlainK op → opNoKeep op → opPlain op
  | .get _, h, _ => h
  | .put _ _ _, h, _ => h
  | .putIgnVal _ _, h, hn => by
    simp only [opPlainK] at h; simp only [opNoKeep] at hn
    rcases h with h | h <;> subst h <;> simp_all [opPlain]
  | .putKeep _ _, _, hn => hn.elim
  | .delete _, _, _ => trivial
  | .txn _ ts es, h, hn => ⟨opsPlain_of_plainK ts h.1 hn.1, opsPlain_of_plainK es h.2 hn.2⟩

theorem opsPlain_of_plainK : ∀ ops : List TxnOp, opsPlainK ops → opsNoKeep ops → opsPlain ops
  | [], _, _ => trivial
  | op :: ops, h, hn => ⟨opPlain_of_plainK op h.1 hn.1, opsPlain_of_plainK ops h.2 hn.2⟩
end

/-- **`txnPlain` is `txnPlainK` keeping no lease.** -/
theorem txnPlain_iff_plainK (t : TxnModel) : txnPlain t ↔ txnPlainK t ∧ txnNoKeep t :=
  ⟨fun h => ⟨txnPlainK_of_plain t h, txnNoKeep_of_plain t h⟩,
   fun h => ⟨opsPlain_of_plainK _ h.1.1 h.2.1, opsPlain_of_plainK _ h.1.2 h.2.2⟩⟩

theorem opsLeased_get : ∀ (ops : List TxnOp) (i : Nat) (op : TxnOp), ops[i]? = some op →
    opsLeased ops → opLeased op
  | [], _, _, h, _ => by simp at h
  | x :: ops, 0, op, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hp.1
  | x :: ops, i + 1, op, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    exact opsLeased_get ops i op h hp.2

theorem txnLeased_branch (t : TxnModel) (b : Bool) (h : txnLeased t) : opsLeased (t.branch b) := by
  unfold TxnModel.branch; cases b
  · exact h.2
  · exact h.1

theorem pathsLeaseOk_get (s0 : List EtcdKv) (L : List w64) : ∀ (ops : List TxnOp) (i : Nat)
    (op : TxnOp), ops[i]? = some op → PathsLeaseOk s0 L ops → PathLeaseOk s0 L op
  | [], _, _, h, _ => by simp at h
  | x :: ops, 0, op, h, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hp.1
  | x :: ops, i + 1, op, h, hp => by
    simp only [List.getElem?_cons_succ] at h
    exact pathsLeaseOk_get s0 L ops i op h hp.2

/-- A put's lease check is its request's lease's (an `IgnoreLease` one's lease `0` by `hz`,
`checkPutRequest`'s; kvscw P5, 2026-12-06: until then of a leased put, `opLeased`, which kept none). -/
theorem putTxnOp_leaseOk (s0 : List EtcdKv) (L : List w64) (o : OpFull)
    (hz : o.ignoreLease = true → o.leaseID = W64 0) (h : PathLeaseOk s0 L (putTxnOp o)) :
    o.leaseID = W64 0 ∨ o.leaseID ∈ L := by
  unfold putTxnOp at h
  cases hv : o.ignoreValue <;> cases hi : o.ignoreLease <;> simp_all [PathLeaseOk]

mutual
/-- **A path's lease checks pass when every lease it names is `0` or live.** -/
theorem pathLeaseOk_of_leases (s0 : List EtcdKv) (L : List w64) :
    ∀ op : TxnOp, (∀ l ∈ opLeases s0 op, l = W64 0 ∨ l ∈ L) → PathLeaseOk s0 L op
  | .get _, _ => by simp [PathLeaseOk]
  | .put _ _ l, h => h l (by simp [opLeases])
  | .putIgnVal _ (some l), h => h l (by simp [opLeases])
  | .putIgnVal _ none, _ => by simp [PathLeaseOk]
  | .putKeep _ _, _ => by simp [PathLeaseOk]
  | .delete _, _ => by simp [PathLeaseOk]
  | .txn cs ts es, h => by
    simp only [opLeases] at h
    simp only [PathLeaseOk]
    split
    · rename_i hc; rw [hc] at h; exact pathsLeaseOk_of_leases s0 L ts h
    · rename_i hc; rw [hc] at h; exact pathsLeaseOk_of_leases s0 L es h

theorem pathsLeaseOk_of_leases (s0 : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp, (∀ l ∈ opsLeases s0 ops, l = W64 0 ∨ l ∈ L) → PathsLeaseOk s0 L ops
  | [], _ => by simp [PathsLeaseOk]
  | op :: ops, h => by
    simp only [opsLeases, List.mem_append] at h
    exact ⟨pathLeaseOk_of_leases s0 L op (fun l hl => h l (Or.inl hl)),
      pathsLeaseOk_of_leases s0 L ops (fun l hl => h l (Or.inr hl))⟩
end

/-- A read-only path names no lease. -/
theorem pathsLeaseOk_get_only (s0 : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp, (∀ op ∈ ops, opIsGet op = true) → PathsLeaseOk s0 L ops
  | [], _ => by simp [PathsLeaseOk]
  | op :: ops, h => by
    refine ⟨?_, pathsLeaseOk_get_only s0 L ops (fun o ho => h o (List.mem_cons_of_mem _ ho))⟩
    have := h op List.mem_cons_self
    cases op <;> simp_all [opIsGet, PathLeaseOk]

end txn
end EtcdGrove
end Perennial
