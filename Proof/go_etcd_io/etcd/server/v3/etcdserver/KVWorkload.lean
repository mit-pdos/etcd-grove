/-
**A cluster's KV workload** (FIT (A) step 2, #81, 2026-12-06; decided #81 7450193460 and 7450481623,
`notes/decisions.md`, "D45 amended: the KV workload restriction stated in the specs' premises"). Pure.
Lean-first (no Rocq counterpart).

`KVWl`: the keys a cluster's writes may name and the longest value they may write, plain data. A cluster's is
chosen at its allocation and pinned by `kvWlIs γk wl` (`InvRequest.lean`); the specs that depend on it take it as
a binder `wl : Option KVWl` (`none`: no restriction) and state `⌜KVOp.inWO wl op⌝` of the operations they write.
The KV invariant's `kvWorkOff` keeps every committed entry's writes within the pinned workload (`kvWlOk`), so the KV
model of the committed log is within it (`kvRaftOfOn_in`; `kvModel_in`, `InvRequest.lean`), and so is every state
of it (`mvcc.stateAt_in`): the reply-size bounds of FIT (A) step 3 rest on it. The walk is `KVKeys.lean`'s, with
`mvcc.ChIn` in place of `mvcc.ChPutsLe`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModelDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVKeys
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.LogIn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-- **A KV workload shape** (FIT (A), #81): the keys writes may name, the longest value they may write and (#81
7457093368, the Watch step) the most key-values one request writes. Plain data. A cluster's is chosen at its allocation (`srvClusterBoot_allocG`'s `wl`) and named by the specs
that depend on it (their binder `wl : Option KVWl`, `none`: no restriction; #81 7450193460). -/
structure KVWl where
  keys : List GoString
  valMax : Nat
  /-- the most key-values one request writes: puts, plus the keys its deletes remove (#81 7457093368: the
  Watch step's bound on one revision's events) -/
  writesMax : Nat

instance KVWl.countable : Pos.Countable KVWl :=
  .ofInjective (fun w => Pos.Countable.encode (w.keys, w.valMax, w.writesMax))
    (fun a b h => by
      have := Pos.encode_inj h
      cases a; cases b; simp_all)

/-- The longest key of the shape. -/
def KVWl.keyMax (w : KVWl) : Nat := (w.keys.map List.length).foldr max 0

/-- A delete of one key (no range end, no prefix, no from-key). -/
def OpFull.oneKey (o : OpFull) : Prop :=
  o.base.rangeEnd = [] ∧ o.withPrefix = false ∧ o.withFromKey = false

instance OpFull.oneKey.decidable (o : OpFull) : Decidable o.oneKey := by
  unfold OpFull.oneKey; infer_instance

mutual
/-- The key-values a transaction operation writes at most (a range delete: every key of the shape;
a nested transaction: its larger branch). -/
def TxnOp.writes (w : KVWl) : TxnOp → Nat
  | .put .. | .putKeep .. | .putIgnVal .. => 1
  | .delete o => if o.oneKey then 1 else w.keys.length
  | .get _ => 0
  | .txn _ ts es => max (TxnOps.writes w ts) (TxnOps.writes w es)
def TxnOps.writes (w : KVWl) : List TxnOp → Nat
  | [] => 0
  | op :: ops => TxnOp.writes w op + TxnOps.writes w ops
end

/-- The key-values an operation writes at most (a range delete: every key of the shape; a transaction: its
larger branch). -/
def KVOp.writes (w : KVWl) : KVOp → Nat
  | .put _ => 1
  | .deleteRange o => if o.oneKey then 1 else w.keys.length
  | .txn t => max (TxnOps.writes w t.thenOps) (TxnOps.writes w t.elseOps)
  | _ => 0

mutual
/-- A transaction operation's writes within `w` (a nested transaction's, recursively). A put that attaches a
lease asks `w.keys.length ≤ w.writesMax`: the lease's revocation or expiry deletes every key attached to it in
one revision, which no `KVOp.inW` sees (#81 7457093368, "Leases"). -/
def TxnOp.inW (w : KVWl) : TxnOp → Prop
  | .put k v l => k ∈ w.keys ∧ v.length ≤ w.valMax ∧ (l = 0 ∨ w.keys.length ≤ w.writesMax)
  | .putKeep k v => k ∈ w.keys ∧ v.length ≤ w.valMax
  | .putIgnVal k l =>                     -- the value kept is the store's; `none` keeps the key's lease
      k ∈ w.keys ∧ (l = none ∨ l = some 0 ∨ w.keys.length ≤ w.writesMax)
  | .txn _ ts es => TxnOps.inW w ts ∧ TxnOps.inW w es
  | .get _ => True
  | .delete _ => True
/-- Every operation's writes within `w`. -/
def TxnOps.inW (w : KVWl) : List TxnOp → Prop
  | [] => True
  | op :: ops => TxnOp.inW w op ∧ TxnOps.inW w ops
end

/-- **An operation's writes within `w`**: its key-values within the keys and the value bound, and at most
`w.writesMax` of them (a delete's removed keys counted; a leased put: see `TxnOp.inW`). A read and a lease
operation write no key-value. -/
def KVOp.inW (w : KVWl) : KVOp → Prop
  | .put o => o.key ∈ w.keys ∧ o.val.length ≤ w.valMax ∧
      (o.leaseID = 0 ∨ w.keys.length ≤ w.writesMax)
  | .deleteRange o => KVOp.writes w (.deleteRange o) ≤ w.writesMax
  | .txn t => TxnOps.inW w t.thenOps ∧ TxnOps.inW w t.elseOps ∧
      KVOp.writes w (.txn t) ≤ w.writesMax
  | _ => True

/-- **Within the optional shape** (`none`: no restriction). -/
def KVOp.inWO (wl : Option KVWl) (op : KVOp) : Prop := ∀ w, wl = some w → op.inW w

theorem KVOp.inWO_none (op : KVOp) : KVOp.inWO none op := fun _ h => nomatch h

/-- **A request's writes within `w`**: the KV operation the server applies of it (`reqKVOp`, by its dispatched
kind; #81 7450653761, the check's item 5: not the request's raw fields). -/
def reqInW (w : KVWl) (rq : apply.IRRModel) : Prop := ∀ op, reqKVOp rq = some op → KVOp.inW w op

def reqInWO (wl : Option KVWl) (rq : apply.IRRModel) : Prop := ∀ w, wl = some w → reqInW w rq

theorem reqInWO_none (rq : apply.IRRModel) : reqInWO none rq := fun _ h => nomatch h

/-- A request whose operation is within the shape is within it. -/
theorem reqInWO_of_op {wl : Option KVWl} {rq : apply.IRRModel} {op : KVOp} (h : reqKVOp rq = some op)
    (hw : KVOp.inWO wl op) : reqInWO wl rq := by
  intro w hw' op' h'
  rw [h] at h'
  cases h'
  exact hw w hw'

/-- **A request of neither a put's, a delete's nor a transaction's kind is within every shape**: its operation,
if any, writes no key-value. -/
theorem reqInW_of_kind (w : KVWl) (rq : apply.IRRModel) (hp : apply.dispatchKind rq ≠ .put)
    (hd : apply.dispatchKind rq ≠ .deleteRange) (ht : apply.dispatchKind rq ≠ .txn) : reqInW w rq := by
  intro op hop
  cases op with
  | put o => exfalso; unfold reqKVOp at hop; split at hop <;> simp_all
  | deleteRange o => exfalso; unfold reqKVOp at hop; split at hop <;> simp_all
  | txn t => exfalso; unfold reqKVOp at hop; split at hop <;> simp_all
  | _ => trivial

/-- A request that is no write (`writeKind`) is within every shape. -/
theorem reqInW_of_nonwrite (w : KVWl) (rq : apply.IRRModel) (h : ¬ writeKind (apply.dispatchKind rq)) :
    reqInW w rq :=
  reqInW_of_kind w rq (fun h' => h (Or.inl h')) (fun h' => h (Or.inr (Or.inl h')))
    (fun h' => h (Or.inr (Or.inr (Or.inl h'))))

/-- **A committed entry's writes within `w`** (as `entryPutsOk`, `KVKeys.lean`): a normal entry's non-empty data
decode to a request within `w` (a conf change and an empty entry carry no request). -/
def entryInW [GooseExts] (w : KVWl) (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → reqInW w rq

/-- **The KV invariant's workload clause**: with a shape, the start log's puts and every committed entry's
writes within it; `none`: `True`. -/
def kvWlOk [GooseExts] (wl : Option KVWl) (log0 : mvcc.Log) (L : List EntryModel) : Prop :=
  ∀ w, wl = some w → mvcc.LogIn w.keys w.valMax log0 ∧ ∀ m ∈ L, entryInW w m

theorem kvWlOk_none [GooseExts] (log0 : mvcc.Log) (L : List EntryModel) : kvWlOk none log0 L :=
  fun _ h => nomatch h

/-- An entry with data that decode to a request within the shape is within it. -/
theorem entryInW_of_data [GooseExts] (w : KVWl) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hd : e.data = d) (hdec : apply.irrDecode d = some rq) (hk : reqInW w rq) : entryInW w e := by
  intro _ _ rq' h
  rw [hd, hdec] at h
  cases h
  exact hk

/-- A conf change is within every shape (it carries no request). -/
theorem entryInW_conf [GooseExts] (w : KVWl) (e : EntryModel) (h : e.typ ≠ W32 0) : entryInW w e :=
  fun ht => absurd ht h

/-- An empty entry is within every shape. -/
theorem entryInW_empty [GooseExts] (w : KVWl) (e : EntryModel) (h : e.data = []) : entryInW w e :=
  fun _ hd => absurd h hd

/-- **The workload clause after one more entry**: the entry within the pinned shape. -/
theorem kvWlOk_snoc [GooseExts] {wl : Option KVWl} {log0 : mvcc.Log} {L : List EntryModel} {e : EntryModel}
    (hL : kvWlOk wl log0 L) (he : ∀ w, wl = some w → entryInW w e) : kvWlOk wl log0 (L ++ [e]) := by
  intro w hw
  refine ⟨(hL w hw).1, fun m hm => ?_⟩
  rcases List.mem_append.1 hm with hm | hm
  · exact (hL w hw).2 m hm
  · rw [List.mem_singleton] at hm; subst hm; exact he w hw

/-- The workload clause of a prefix. -/
theorem kvWlOk_prefix [GooseExts] {wl : Option KVWl} {log0 : mvcc.Log} {L L' : List EntryModel}
    (hp : L' <+: L) (hL : kvWlOk wl log0 L) : kvWlOk wl log0 L' :=
  fun w hw => ⟨(hL w hw).1, fun m hm => (hL w hw).2 m (hp.subset hm)⟩

/-! ## The model's keys and values within the shape (`KVKeys.lean`'s walk) -/

theorem chIn_dels {α : Type} (ks : List GoString) (vm : Nat) (xs : List α) (f : α → GoString) :
    mvcc.ChIn ks vm (xs.map fun x => .del (f x)) := by
  intro k v l h
  obtain ⟨_, _, h⟩ := List.mem_map.1 h
  cases h

theorem chIn_append {ks : List GoString} {vm : Nat} {a b : List mvcc.Change} (ha : mvcc.ChIn ks vm a)
    (hb : mvcc.ChIn ks vm b) : mvcc.ChIn ks vm (a ++ b) := by
  intro k v l h
  rcases List.mem_append.1 h with h | h
  · exact ha k v l h
  · exact hb k v l h

theorem LogIn.snoc {ks : List GoString} {vm : Nat} {L : mvcc.Log} {cs : List mvcc.Change}
    (h : mvcc.LogIn ks vm L) (hc : mvcc.ChIn ks vm cs) : mvcc.LogIn ks vm (L ++ [cs]) := by
  intro c hcs
  rcases List.mem_append.1 hcs with hcs | hcs
  · exact h c hcs
  · rw [List.mem_singleton] at hcs; subst hcs; exact hc

/-- A stored value read from a state within the shape is within its value bound (`[]` if absent). -/
theorem findKey_val_in {ks : List GoString} {vm : Nat} (k : GoString) {s : List EtcdKv}
    (hs : ∀ v ∈ s, mvcc.KvIn ks vm v) : (((mvcc.findKey k s).map EtcdKv.value).getD []).length ≤ vm := by
  cases h : mvcc.findKey k s with
  | none => simp
  | some v => simpa using (hs v (List.mem_of_find?_eq_some h)).2

mutual
/-- **A server's run of operations within the shape puts only keys and values within it** (`srvOps_keys`). -/
theorem srvOps_in {w : KVWl} (s0 : List EtcdKv) (r : w64) :
    ∀ (ops : List TxnOp) (s : List EtcdKv), (∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) →
      TxnOps.inW w ops → mvcc.ChIn w.keys w.valMax (txn.srvOps s0 r s ops).1
  | [], s, _, _ => by simp [txn.srvOps_nil, mvcc.ChIn]
  | op :: ops, s, hs, hp => by
    rw [txn.srvOps_cons]
    have h1 := srvOp_in s0 r op s hs hp.1
    exact chIn_append h1
      (srvOps_in s0 r ops _ (mvcc.applyChanges_in r _ h1 s hs) hp.2)

/-- One operation's changes within the shape (`srvOps_in`). -/
theorem srvOp_in {w : KVWl} (s0 : List EtcdKv) (r : w64) :
    ∀ (op : TxnOp) (s : List EtcdKv), (∀ v ∈ s, mvcc.KvIn w.keys w.valMax v) → TxnOp.inW w op →
      mvcc.ChIn w.keys w.valMax (txn.srvOp s0 r s op).1
  | .get o, s, _, _ => by simp [txn.srvOp, mvcc.ChIn]
  | .put k v l, s, _, hp => by
    simp only [TxnOp.inW] at hp
    simp only [txn.srvOp, mvcc.ChIn, List.mem_singleton, mvcc.Change.put.injEq]
    rintro k' v' l' ⟨rfl, rfl, -⟩; exact ⟨hp.1, hp.2.1⟩
  | .putKeep k v, s, _, hp => by
    simp only [TxnOp.inW] at hp
    simp only [txn.srvOp, mvcc.ChIn, List.mem_singleton, mvcc.Change.put.injEq]
    rintro k' v' l' ⟨rfl, rfl, -⟩; exact hp
  | .putIgnVal k l, s, hs, hp => by
    simp only [TxnOp.inW] at hp
    simp only [txn.srvOp, mvcc.ChIn, List.mem_singleton, mvcc.Change.put.injEq]
    rintro k' v' l' ⟨rfl, rfl, -⟩; exact ⟨hp.1, findKey_val_in _ hs⟩
  | .delete o, s, _, _ => by
    simp only [txn.srvOp]
    intro k v l h
    obtain ⟨_, _, h⟩ := List.mem_map.1 h
    cases h
  | .txn cs ts es, s, hs, hp => by
    rw [txn.srvOp_txn]
    split
    · exact srvOps_in s0 r ts s hs hp.1
    · exact srvOps_in s0 r es s hs hp.2
end

theorem commitLog_in {ks : List GoString} {vm : Nat} {log : mvcc.Log} {pend : List mvcc.Change}
    (hl : mvcc.LogIn ks vm log) (hp : mvcc.ChIn ks vm pend) :
    mvcc.LogIn ks vm (mvcc.commitLog log pend) := by
  unfold mvcc.commitLog
  split
  · exact hl
  · exact LogIn.snoc hl hp

/-- **A request within the shape appends only key-values within it** (`backendLog`). -/
theorem backendLog_in (w : KVWl) (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log)
    (hk : reqInW w rq) (hl : mvcc.LogIn w.keys w.valMax log) :
    mvcc.LogIn w.keys w.valMax (backendLog lt rq log) := by
  have hsv := mvcc.stateAfter_in hl
  unfold backendLog
  split
  · rename_i hd
    split
    · rename_i op hop
      have hin : KVOp.inW w (.put op) := hk _ (by simp [reqKVOp, hd, hop])
      split
      · exact hl
      split
      · exact hl
      · apply LogIn.snoc hl
        simp only [mvcc.ChIn, List.mem_singleton, txn.putChangeOf, mvcc.Change.put.injEq]
        rintro k v l ⟨rfl, rfl, -⟩
        refine ⟨hin.1, ?_⟩
        unfold txn.putValOf
        split
        · exact findKey_val_in _ hsv
        · exact hin.2.1
    · exact hl
  · split
    · exact commitLog_in hl (by unfold txn.delChanges; exact chIn_dels _ _ _ _)
    · exact hl
  · rename_i hd
    split
    · rename_i t ht
      have hin : KVOp.inW w (.txn t) := hk _ (by simp [reqKVOp, hd, ht])
      split
      · apply commitLog_in hl
        unfold txn.srvRunTxn TxnModel.branch
        split
        · exact srvOps_in _ _ _ _ hsv hin.1
        · exact srvOps_in _ _ _ _ hsv hin.2.1
      · exact hl
    · exact hl
  · split
    · split
      · apply commitLog_in hl
        unfold revokeChanges
        exact chIn_dels _ _ _ _
      · exact hl
    · exact hl
  · exact hl

theorem chainLog_in (w : KVWl) (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log)
    (hk : reqInW w rq) (hl : mvcc.LogIn w.keys w.valMax log) :
    ∀ c : apply.Chain, mvcc.LogIn w.keys w.valMax (chainLog c rq lt log)
  | .backend => backendLog_in w lt rq log hk hl
  | .corrupt c => by
    simp only [chainLog]; split
    · exact hl
    · exact chainLog_in w rq lt log hk hl c
  | .capped c => by
    simp only [chainLog]; split
    · exact hl
    · exact chainLog_in w rq lt log hk hl c
  | .auth _ c => by simp only [chainLog]; exact chainLog_in w rq lt log hk hl c
  | .quota c => by simp only [chainLog]; exact chainLog_in w rq lt log hk hl c

/-- **An entry within the shape appends only key-values within it** (`kvEntry`). -/
theorem kvEntry_in [GooseExts] (w : KVWl) (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (hm : entryInW w m) (hl : mvcc.LogIn w.keys w.valMax log) :
    mvcc.LogIn w.keys w.valMax (kvEntry c₀ ch lt log m) := by
  unfold kvEntry
  split
  · rename_i ht
    split
    · exact hl
    · rename_i hd
      split
      · rename_i rq hdec
        have hk := hm ht hd rq hdec
        unfold dispatchLog
        split
        · exact hl
        · split
          · exact chainLog_in w rq lt log hk hl ch
          · exact hl
      · exact hl
  · exact hl

/-- **The mode-`on` model of a log within the shape, from a start within it, is within it** (`kvRaftOfOn_keys`:
an admin step and a refused request keep the log). -/
theorem kvRaftOfOn_in [GooseExts] (w : KVWl) (c₀ : w64) (ch : apply.Chain) :
    ∀ (s₀ : OnState) (A : List EntryModel), (∀ m ∈ A, entryInW w m) →
      mvcc.LogIn w.keys w.valMax s₀.2.1 → mvcc.LogIn w.keys w.valMax (kvRaftOfOn c₀ ch s₀ A).2.1
  | s₀, [], _, hl => hl
  | s₀, m :: A, hA, hl => by
    have hk : kvRaftOfOn c₀ ch s₀ (m :: A) = kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s₀ m) A := rfl
    rw [hk]
    apply kvRaftOfOn_in w c₀ ch _ A (fun m' h => hA m' (by simp [h]))
    have hm := hA m (by simp)
    unfold kvEntryOn
    split
    · split
      · split
        · exact hl
        · split
          · exact hl
          · split
            · exact hl
            · exact kvEntry_in w c₀ ch s₀.2.2 s₀.2.1 m hm hl
      · exact hl
    · exact kvEntry_in w c₀ ch s₀.2.2 s₀.2.1 m hm hl

end EtcdGrove
end Perennial
