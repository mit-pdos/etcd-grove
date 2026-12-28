/-
**The KV model of the committed raft log: the definitions** (unit T1, 2026-10-14; unit T2,
2026-10-15: every KV operation; `notes/decisions.md`, "Put and Get as persistent atomic updates
linearized by raft" and "Every KV operation as a persistent atomic update on the whole state").
Pure. Lean-first (no Rocq counterpart).

A persistent atomic update fires at **commit**, before any member applies the entry, so the KV
state after a committed log must be a function of the log. The apply package's model
(`apply.applyStep`, `apply.chainStep`) is a relation. This file gives the function, `kvRaftOf`, and
says exactly where the relation departs from it.

- **Plain requests** (`plainReq`): a put with lease `0` (any other flags), a range, a delete, a
  plain transaction (`txn.txnPlain`: gets at revision `0`, puts with lease `0` and no
  `IgnoreLease`), or a request that does not touch the store (2026-10-15, unit T2; T1 had puts
  without ignore flags and deletes without `PrevKv` only). A put, delete or transaction must not
  also carry a field that makes `Apply` skip it (`noSideEffect`) or check admin permission
  (`needAdminPermission`). Excluded: compaction, lease grant and revocation, alarm requests and
  `AuthEnable` (their outcomes, or the outcomes of later requests, depend on stores that the model
  treats as oracles), and a put or transaction naming a lease (the lessor's lookup). D19k
  (2026-10-18): narrowed to the kinds the verified proposers send, the KV writes and the
  monitors' `ClusterMemberAttrSet`/`ClusterVersionSet` (no range, no auth or other request whose
  answer's error the apply package leaves open), none with an auth field set. D19q (2026-10-18):
  that set is now `plainCover`, what the generic proofs cover; `plainReq` is it at the kinds the
  verified proposers send (`putgetKind`; D45, 2026-10-25: no workload parameter, D19q's
  `SrvWorkload`, any more).
- **The deterministic step** (`chainLog`, `dispatchLog`, `kvEntry`) and the fold `kvRaftOf c₀ ch log₀
  A` over raft entries: an empty entry, a conf change and an entry at or below the consistent
  index `c₀` change nothing.
- **Where the relation departs from it** (`applyStep_plain`, `batchStep_plain`, `KVModel.lean`):
  for a plain request, every outcome the relation allows changes the log as `dispatchLog` does
  and leaves the chain alone, unless the chain is not `kvExact` (an enabled auth layer's
  rejection, a capped layer's), the log unchanged. The start's chain is `kvExact`.
- **The state** (`KVState`, `kvStateOf`: the store at its latest revision; 2026-10-15, unit T2)
  and **an operation's step on it** (`KVOp`, `kvOpStep`, `reqKVOp`, `kvReqStep`): the backend's
  log follows the state (`kvStateOf_backendLog`), so the KV ghost state can be the state.
- **Shape** (`kvEntry_grow`, `kvRaftOf_prefix`) and the **intermediate value lemma** (`kvRaftOf_ivt`): a log
  between `kvRaftOf A₀` and `kvRaftOf B` (prefix order) is `kvRaftOf A` for some `A` between `A₀` and `B`,
  because each entry appends at most one revision.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

/-! ## Plain requests and entries -/

/-- **The requests the generic proofs cover** (the KV model below, `KVModel.lean`; the
shapes, `WorkloadDefs.lean`): until the workload
parameter (D19q, 2026-10-18) this was `plainReq` itself. 2026-10-15 (unit T2): a put with any
flags but a lease, any delete, a plain transaction (`txn.txnPlain`: its gets at revision `0`, its
puts with no lease and no `IgnoreLease`). D19k (2026-10-18): only the kinds the verified proposers
send (the KV writes, the monitors' member attributes and cluster version), none with an auth
field set (`needAdminPermission`); every other kind was `True` and its answer's error unknown,
which kept `applyEntryNormal`'s NOSPACE branch reachable in the model. D22 (2026-10-23): a
cluster request has no side-effect-free field set either (`noSideEffect`: with one, `Apply` skips
it on a member where no one waits for it, so the rest buckets would depend on where the request
was proposed). A workload admitting
more (a lease-enabled one: `LeaseGrant`, `LeaseRevoke`) extends this predicate and the generic
proofs over it. (kvscw P5, #84, 2026-12-06) A transaction's puts may also keep the key's lease
(`txn.txnPlainK`: `IgnoreLease`, which the deployments that never enable auth send), with the wire's lease
`0` under `IgnoreLease` (`txn.TxnModelW.wireOk`, `checkPutRequest`'s), so the kept lease is the
key's, `0` in a log that attaches none. -/
def plainCover (rq : apply.IRRModel) : Prop :=
  match apply.dispatchKind rq with
  | .put => apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false ∧
      ∀ op, rq.put = some op → op.leaseID = W64 0
  | .deleteRange => apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false
  | .txn => apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false ∧
      (∀ t, rq.txn = some t → txn.txnPlainK t) ∧ ∀ tw, rq.txnW = some tw → tw.wireOk
  | .clusterVersionSet | .clusterMemberAttrSet =>
      apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false
  | _ => False

/-- **`plainCover` without its lease conditions** (auth-lease S3a2 §4): the kinds and flags the generic apply
arms read (no side-effect-free field, no admin field), true of a plain request (`kvCover_of_plainCover`) and of
a leased put or transaction of the auth-on log (`kvCover_of_plainReqL`). The lemmas that read only these facts
are stated over it. -/
def kvCover (rq : apply.IRRModel) : Prop :=
  match apply.dispatchKind rq with
  | .put | .deleteRange | .txn | .clusterVersionSet | .clusterMemberAttrSet =>
      apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false
  | _ => False

theorem kvCover_of_plainCover (rq : apply.IRRModel) (h : plainCover rq) : kvCover rq := by
  unfold plainCover at h; unfold kvCover
  split <;> rename_i hk <;> simp only [hk] at h
  all_goals first | exact h.elim | exact ⟨h.1, h.2.1⟩ | exact ⟨h.1, h.2⟩

/-- **A KV operation** as the server applies it. -/
inductive KVOp where
  | put (o : OpFull)
  | range (o : OpFull)
  | deleteRange (o : OpFull)
  | txn (t : TxnModel)
  /-- (unit T3, 2026-10-24) `LeaseGrant(id, ttl)`, its id fixed before the proposal -/
  | leaseGrant (id ttl : w64)
  /-- (unit T3) `LeaseRevoke(id)` -/
  | leaseRevoke (id : w64)

/-- **A key-value operation** (unit T3): not a lease's grant or revocation. -/
def KVOp.isKV : KVOp → Prop
  | .leaseGrant _ _ => False
  | .leaseRevoke _ => False
  | _ => True

/-- **The KV operation of a request**, by `dispatch`'s kind. -/
def reqKVOp (rq : apply.IRRModel) : Option KVOp :=
  match apply.dispatchKind rq with
  | .put => rq.put.map .put
  | .range => rq.range.map .range
  | .deleteRange => rq.deleteRange.map .deleteRange
  | .txn => rq.txn.map .txn
  | .leaseGrant => rq.leaseGrant.map fun g => .leaseGrant g.id g.ttl
  | .leaseRevoke => rq.leaseRevoke.map .leaseRevoke
  | _ => none

/-- **The kinds the server's verified proposers send**: the KV writes and the monitors' requests
(D45, 2026-10-25: a fact of the proposers, not a parameter; until then D19q's workload record,
`SrvWorkload`, whose one instance admitted exactly these). -/
def putgetKind (k : apply.ReqKind) : Prop :=
  k = .put ∨ k = .deleteRange ∨ k = .txn ∨ k = .clusterMemberAttrSet ∨ k = .clusterVersionSet

/-- **A plain request**: covered by the generic proofs (`plainCover`, the D19k narrowing), of a
kind the server's verified proposers send (`putgetKind`). -/
def plainReq (rq : apply.IRRModel) : Prop :=
  plainCover rq ∧ putgetKind (apply.dispatchKind rq)

/-- A request's kind does not depend on the header the server stamps. -/
theorem putgetKind_header (rq : apply.IRRModel) (hm : apply.HeaderModel)
    (h : putgetKind (apply.dispatchKind rq)) :
    putgetKind (apply.dispatchKind { rq with header := some hm }) := by
  simpa [apply.dispatchKind] using h

/-- A KV write's kind is a proposer's. -/
theorem putgetKind_kv (rq : apply.IRRModel) (h : apply.dispatchKind rq = .put ∨
    apply.dispatchKind rq = .deleteRange ∨ apply.dispatchKind rq = .txn) :
    putgetKind (apply.dispatchKind rq) := by
  unfold putgetKind; rcases h with h | h | h <;> simp [h]

/-- A monitor's request's kind is a proposer's. -/
theorem putgetKind_cluster (rq : apply.IRRModel) (h : apply.dispatchKind rq = .clusterMemberAttrSet ∨
    apply.dispatchKind rq = .clusterVersionSet) : putgetKind (apply.dispatchKind rq) := by
  unfold putgetKind; rcases h with h | h <;> simp [h]

/-- **A plain entry**: a normal entry with data decodes to a plain request (an empty entry and a
conf change are plain). -/
def plainEntry (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq → plainReq rq

/-- **A plain log**: every entry plain. -/
def plainLog (A : List EntryModel) : Prop := ∀ m ∈ A, plainEntry m

/-- **A compaction request in M2's scope**, as `EtcdServer.Compact` proposes it
(`&pb.InternalRaftRequest{Compaction: r}`): of the kind `compaction`, at a revision `≥ 1` (M2, the
storage side, 2026-10-30: **M2's scope restriction**, the user's Q7 (a), the approval's item 35: no
compaction at revision `0`, `nonissues/etcd-restore-scheduled-compact-zero.md`; `EtcdServer.Compact.spec`'s
premise `1 ≤ r`), with no side-effect-free field (`Apply` would skip it without a waiter) and no admin
field (the auth layer's admin check would reject it) beside it (M2's apply side, item 5, review round
1's F-4: so `Apply` dispatches it on every member). `Compact`'s request has nothing else set. -/
def compactPropOk (rq : apply.IRRModel) : Prop :=
  (apply.dispatchKind rq = .compaction ∧ ∃ r : w64, rq.compaction = some r ∧ 1 ≤ sint.Z r) ∧
    apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false

/-- A plain request is no compaction. -/
theorem plainReq_nonCmp (rq : apply.IRRModel) (h : plainReq rq) :
    apply.dispatchKind rq ≠ .compaction := by
  intro hk
  have := h.2
  rw [hk] at this
  simp [putgetKind] at this

/-- A plain request is no revocation (ledger 2026-12-07: no claim skips it, `apply.not_claimSkips_kind`). -/
theorem plainReq_nonRevoke (rq : apply.IRRModel) (h : plainReq rq) :
    apply.dispatchKind rq ≠ .leaseRevoke := by
  intro hk
  have := h.2
  rw [hk] at this
  simp [putgetKind] at this

/-- **A lease grant admitted in a cluster that grants leases** (the lease-grant stage, B1/B2 commit 3,
2026-11-02): the mode `lm` (`KVNames.lm`, X7 option (iii)) not `none` and the request a grant the apply thread admits
(`apply.grantKindOk`). In a cluster that grants none, `False`. -/
def grantPropOk (lm : lease.Mode) (rq : apply.IRRModel) : Prop := lm ≠ .none ∧ apply.grantKindOk rq

theorem grantPropOk_false (rq : apply.IRRModel) : ¬ grantPropOk .none rq := fun h => h.1 rfl

/-- **A revocation admitted in a cluster that revokes leases** (the lease-expiry plan's X7,
2026-11-04): the mode `revocable` and the request a revocation the apply thread admits
(`apply.revokeKindOk`). In any other mode, `False`. -/
def revokePropOk (lm : lease.Mode) (rq : apply.IRRModel) : Prop :=
  lm = .revocable ∧ apply.revokeKindOk rq

theorem revokePropOk_none (rq : apply.IRRModel) : ¬ revokePropOk .none rq := fun h => by
  cases h.1

/-- **A lease-primary claim admitted** (lease timing S5 stage B, ledger 2026-12-07, "the proposal and entry
predicates admit a `LeasePrimary` request"): a request the apply thread admits as a claim
(`apply.leasePrimaryKindOk`), at every lease mode: the leader's `leasePrimaryLoop` proposes one whatever the
cluster's mode. It is no write (`primaryPropOk_nonwrite`): the entry changes no KV state, lease table or auth
state; the claim it makes is the KV fold's (`claimStep`). -/
def primaryPropOk (rq : apply.IRRModel) : Prop := apply.leasePrimaryKindOk rq

theorem primaryPropOk_nonCmp (rq : apply.IRRModel) (h : primaryPropOk rq) :
    apply.dispatchKind rq ≠ .compaction := by
  rw [h.1]; decide

/-- **An alarm request the server admits** (#89 piece E, 2026-12-24; until then an alarm read only, `#98 Alarm GET`): a
request the apply thread admits as an alarm request (`apply.alarmKindOk`: a `GET`, an `ACTIVATE` of `NOSPACE`, a
`DEACTIVATE`), at every lease mode. It is no write (`alarmPropOk_nonwrite`) and no claim: the entry changes no KV
state, lease table or auth state, only the log's alarm set (`kvAlarms`) and with it the chain (`kvChainAt`). -/
def alarmPropOk (rq : apply.IRRModel) : Prop := apply.alarmKindOk rq

theorem alarmPropOk_nonCmp (rq : apply.IRRModel) (h : alarmPropOk rq) :
    apply.dispatchKind rq ≠ .compaction := by
  rw [h.1]; decide

/-- **A leased transaction in the auth-on log** (auth-lease S3a): plain but for its puts' leases (its gets
at revision `0`, no `IgnoreLease`, `IgnoreValue` as a plain one's, a put's lease free): `txn.txnLeased`
keeping no lease (`txn.txnNoKeep`; kvscw P5, 2026-12-06: `txn.txnLeased` alone until P5 widened it to
keep-lease puts, so this predicate means what it meant). -/
def txnPlainL (t : TxnModel) : Prop := txn.txnLeased t ∧ txn.txnNoKeep t

theorem txnPlainL_of_plain (t : TxnModel) (h : txn.txnPlain t) : txnPlainL t :=
  ⟨txn.txnLeased_of_plain t h, txn.txnNoKeep_of_plain t h⟩

/-- A leased transaction of the auth-on log is one of the txn specs' (`txn.txnLeased`). -/
theorem txnLeased_of_txnPlainL (t : TxnModel) (h : txnPlainL t) : txn.txnLeased t := h.1

/-- **A request of the auth-on log at the lease mode `lm`** (auth-lease S3a): a plain request
(`plainReq`), or, at the revocable mode, a put with any lease or a transaction plain but for its puts'
leases (`txnPlainL`), as `plainCover` otherwise (no side-effect-free field, no admin field). -/
def plainReqL (lm : lease.Mode) (rq : apply.IRRModel) : Prop :=
  plainReq rq ∨ (lm = .revocable ∧ apply.noSideEffect rq = false ∧
    apply.needAdminPermission rq = false ∧
    (apply.dispatchKind rq = .put ∨
      (apply.dispatchKind rq = .txn ∧ ∀ t, rq.txn = some t → txnPlainL t)))

/-- At the lease mode `none` a request of the auth-on log is a plain one. -/
theorem plainReqL_none (rq : apply.IRRModel) : plainReqL .none rq ↔ plainReq rq := by
  unfold plainReqL
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · cases h
  · exact Or.inl

theorem plainReqL_of_plainReq (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReq rq) :
    plainReqL lm rq := Or.inl h

/-- (auth-lease S3a2 §4) **What the apply arms read of a request of the auth-on log**: no side-effect-free
field, no admin field, a kind the proposers send (`putgetKind`); a plain request's or a leased one's. -/
theorem plainReqL_facts (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReqL lm rq) :
    apply.noSideEffect rq = false ∧ apply.needAdminPermission rq = false ∧
      putgetKind (apply.dispatchKind rq) := by
  rcases h with ⟨hc, hk⟩ | ⟨-, hns, hna, hk | ⟨hk, -⟩⟩
  · refine ⟨?_, ?_, hk⟩ <;> unfold plainCover at hc <;>
      rcases hk with hk | hk | hk | hk | hk <;> rw [hk] at hc <;> simp only at hc <;>
      first | exact hc.1 | exact hc.2.1 | exact hc.2
  · exact ⟨hns, hna, Or.inl hk⟩
  · exact ⟨hns, hna, Or.inr (Or.inr (Or.inl hk))⟩

/-- A request of the auth-on log is covered (`kvCover`). -/
theorem kvCover_of_plainReqL (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReqL lm rq) : kvCover rq := by
  rcases h with ⟨hc, -⟩ | ⟨-, hns, hna, hk | ⟨hk, -⟩⟩
  · exact kvCover_of_plainCover rq hc
  · unfold kvCover; rw [hk]; exact ⟨hns, hna⟩
  · unfold kvCover; rw [hk]; exact ⟨hns, hna⟩

/-- A request of the auth-on log is no compaction. -/
theorem plainReqL_nonCmp (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReqL lm rq) :
    apply.dispatchKind rq ≠ .compaction := by
  have hk := (plainReqL_facts lm rq h).2.2
  unfold putgetKind at hk
  rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> decide

/-- A request of the auth-on log is plain, or a put or a transaction (a KV kind). -/
theorem plainReqL_cases (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReqL lm rq) :
    plainReq rq ∨ (apply.dispatchKind rq = .put ∨ apply.dispatchKind rq = .txn) := by
  rcases h with h | ⟨-, -, -, hk | ⟨hk, -⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

/-- The widest lease mode admits every request of the auth-on log. -/
theorem plainReqL_revocable (lm : lease.Mode) (rq : apply.IRRModel) (h : plainReqL lm rq) :
    plainReqL .revocable rq := by
  rcases h with h | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- Off the revocable mode a request of the auth-on log is a plain one (#90 step 2: the auth-off log's
leased writes are the revocable mode's). -/
theorem plainReqL_of_ne (lm : lease.Mode) (rq : apply.IRRModel) (hlm : lm ≠ .revocable)
    (h : plainReqL lm rq) : plainReq rq :=
  h.elim id (fun h' => absurd h'.1 hlm)

/-- **A plain entry** (M2's apply side, item 5): a plain request, or a compaction in M2's scope
(the `cmp` removal's Stage B, 2026-12-06: at any mode; Stage B′: no mode); (the lease-grant stage, B1/B2 commit 3,
2026-11-02) or, in a cluster that grants leases (`lg`), a grant (`grantPropOk`); (the lease-expiry
plan's X7) or, in the revocable mode, a revocation (`revokePropOk`). At `lg = false` it means what it
meant (`plainEntryM_lg_false`) but for a lease-primary claim (`primaryPropOk`, at every mode: lease timing
S5 stage B, ledger 2026-12-07). (#90 step 2, ledger 2026-12-08, "real auth-off leased transactions") Its
first disjunct a request of the auth-on log at the mode (`plainReqL lm`, in place of `plainReq`): at the
revocable mode a put with any lease or a leased transaction too. (#98 Alarm GET, ledger 2026-12-19) Or an alarm
request (`alarmPropOk`, at every mode). -/
def plainEntryM (lm : lease.Mode) (m : EntryModel) : Prop :=
  m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
    plainReqL lm rq ∨ compactPropOk rq ∨ grantPropOk lm rq ∨ revokePropOk lm rq ∨ primaryPropOk rq ∨
      alarmPropOk rq

/-- **A plain log in the lease mode**: every entry plain in the mode. -/
def plainLogM (lm : lease.Mode) (A : List EntryModel) : Prop := ∀ m ∈ A, plainEntryM lm m

/-- **In a cluster that grants none, the old reading** (no grant disjunct). -/
theorem plainEntryM_lg_false (m : EntryModel) (h : plainEntryM .none m) :
    m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
      plainReq rq ∨ compactPropOk rq ∨ primaryPropOk rq ∨ alarmPropOk rq := by
  intro ht hd rq hrq
  rcases h ht hd rq hrq with h | h | h | h | h | h
  · exact Or.inl ((plainReqL_none rq).1 h)
  · exact Or.inr (Or.inl h)
  · exact absurd h (grantPropOk_false rq)
  · exact absurd h (revokePropOk_none rq)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem plainEntryM_of (lm : lease.Mode) (m : EntryModel) (h : plainEntry m) : plainEntryM lm m :=
  fun ht hd rq hrq => Or.inl (Or.inl (h ht hd rq hrq))

theorem plainLogM_of (lm : lease.Mode) (A : List EntryModel) (h : plainLog A) : plainLogM lm A :=
  fun m hm => plainEntryM_of lm m (h m hm)

theorem plainLogM_append (lm : lease.Mode) (A B : List EntryModel) :
    plainLogM lm (A ++ B) ↔ plainLogM lm A ∧ plainLogM lm B := by
  unfold plainLogM
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩,
    fun h m hm => hm.elim (h.1 m) (h.2 m)⟩

theorem plainLog_append (A B : List EntryModel) :
    plainLog (A ++ B) ↔ plainLog A ∧ plainLog B := by
  unfold plainLog
  simp only [List.mem_append]
  constructor
  · intro h; exact ⟨fun m hm => h m (Or.inl hm), fun m hm => h m (Or.inr hm)⟩
  · rintro ⟨h1, h2⟩ m (hm | hm)
    · exact h1 m hm
    · exact h2 m hm

/-- The log `L` after the applied index `ai₀`, entry by entry (2026-10-16, stage R7b: what raft's
commit step establishes, `srvIdxOk` without its overflow bound): consecutive indices from
`ai₀ + 1`, normal entries and v1 conf changes. -/
abbrev srvIdxOkW [GooseExts] (ai₀ : w64) (L : List EntryModel) : Prop :=
  ∀ (n : Nat) (m : EntryModel), L[n]? = some m →
    uint.Z m.index = uint.Z ai₀ + 1 + n ∧
      (m.typ = W32 0 ∨ (m.typ = W32 1 ∧ isConfChangeEncoding m.data))

/-- The log `L` after the applied index `ai₀`: consecutive indices from `ai₀ + 1`, no overflow,
normal entries and v1 conf changes. (The overflow bound is on the *next* index, `ai₀ + 1 + |L|`,
which raft's commit step cannot promise: the KV invariant keeps `srvIdxOkW`, and the bound comes
with a `Ready`'s batch, a premise on the run, `rnLogFits`; 2026-10-16, stage R7b.) -/
def srvIdxOk [GooseExts] (ai₀ : w64) (L : List EntryModel) : Prop :=
  uint.Z ai₀ + 1 + L.length < 2 ^ 64 ∧ srvIdxOkW ai₀ L

/-- A prefix of a consecutive log is consecutive. -/
theorem srvIdxOkW_prefix [GooseExts] (ai₀ : w64) (A B : List EntryModel) (h : srvIdxOkW ai₀ B) (hp : A <+: B) :
    srvIdxOkW ai₀ A := by
  intro n m hm
  obtain ⟨r, rfl⟩ := hp
  exact h n m (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]; exact hm)

/-- **One entry on** (2026-10-16, stage R7b: what a firing of the server's update gives): the
entry at the next index, normal or a v1 conf change. -/
theorem srvIdxOkW_snoc [GooseExts] (ai₀ : w64) (L : List EntryModel) (e : EntryModel) (h : srvIdxOkW ai₀ L)
    (hidx : uint.Z e.index = uint.Z ai₀ + 1 + L.length)
    (hty : e.typ = W32 0 ∨ (e.typ = W32 1 ∧ isConfChangeEncoding e.data)) :
    srvIdxOkW ai₀ (L ++ [e]) := by
  intro n m hm
  rcases Nat.lt_or_ge n L.length with hn | hn
  · rw [List.getElem?_append_left hn] at hm
    exact h n m hm
  · rw [List.getElem?_append_right hn] at hm
    have hn' : n = L.length := by
      have := (List.getElem?_eq_some_iff.mp hm).1
      simp only [List.length_singleton] at this
      omega
    subst hn'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm
    exact ⟨hidx, hty⟩

/-- `srvIdxOk` from the entry-wise facts and the bound. -/
theorem srvIdxOk_of_W [GooseExts] (ai₀ : w64) (L : List EntryModel) (h : srvIdxOkW ai₀ L)
    (hb : uint.Z ai₀ + 1 + L.length < 2 ^ 64) : srvIdxOk ai₀ L := ⟨hb, h⟩

/-! ## The deterministic step -/

/-- **The lessor's table** (unit T3, 2026-10-24): every live lease's id and granted TTL, in
grant order. Not a function of the mvcc log: a grant makes no revision. -/
abbrev LeaseTable := List (w64 × w64)

/-- The live leases' ids. -/
def LeaseTable.ids (ls : LeaseTable) : List w64 := ls.map Prod.fst

/-- **The records' TTLs `f` at least the table's, and at most `MaxLeaseTTL`** (the lease-expiry plan's
S2–S4, Q-S6 (A-ii), 2026-11-05): each live lease's record TTL at least the TTL its grant requested (the
table's, the request's `TTL`), as the lessor's `grantTTL` makes it (`lease.grantTTL_ge`). (Review r1 F14:
until then `leaseTTLsAbove`; its one-request form is `apply.grantTTLOk`, which `grantPost` and the
chain's specs take.) (2026-12-09, coordinator-E #84 7553499780, design (a): two-sided, generalized in
place) And at most `maxLeaseTTL`: the record is `grantTTL mt req` of the granting member's
`minLeaseTTL` `mt ≤ MaxLeaseTTL` (`lease.lessorCfg`) and an accepted request `req ≤ MaxLeaseTTL`
(`leaseGrantOk`); `Recover` reads the records back unchanged (`lessor.go:808-834` raises in memory only). -/
def leaseTTLsGeReq (T : LeaseTable) (f : w64 → w64) : Prop :=
  ∀ p ∈ T, sint.Z p.2 ≤ sint.Z (f p.1) ∧ sint.Z (f p.1) ≤ maxLeaseTTL

theorem leaseTTLsGeReq_nil (f : w64 → w64) : leaseTTLsGeReq [] f := fun _ h => absurd h List.not_mem_nil

theorem leaseTTLsGeReq_of_ids_nil {T : LeaseTable} (h : T.ids = []) (f : w64 → w64) :
    leaseTTLsGeReq T f := by
  have : T = [] := List.map_eq_nil_iff.mp h
  subst this; exact leaseTTLsGeReq_nil f

theorem leaseTTLsGeReq_sub {T T' : LeaseTable} {f : w64 → w64} (h : leaseTTLsGeReq T f)
    (hs : ∀ p ∈ T', p ∈ T) : leaseTTLsGeReq T' f := fun p hp => h p (hs p hp)

theorem leaseTTLsGeReq_congr {T : LeaseTable} {f f' : w64 → w64} (h : leaseTTLsGeReq T f)
    (he : ∀ id ∈ T.ids, f' id = f id) : leaseTTLsGeReq T f' := fun p hp => by
  rw [he p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)]; exact h p hp

/-- (#90 pg54) **The records' TTLs are their grants'**: each lease's record has the TTL a lessor of minimum TTL
`mt` gives its request. -/
def leaseTTLsMt (mt : w64) (T : LeaseTable) (f : w64 → w64) : Prop :=
  ∀ p ∈ T, f p.1 = lease.grantTTL mt p.2

theorem leaseTTLsMt_nil (mt : w64) (f : w64 → w64) : leaseTTLsMt mt [] f :=
  fun _ h => absurd h List.not_mem_nil

theorem leaseTTLsMt_of_ids_nil {mt : w64} {T : LeaseTable} (h : T.ids = []) (f : w64 → w64) :
    leaseTTLsMt mt T f := by
  have : T = [] := List.map_eq_nil_iff.mp h
  subst this; exact leaseTTLsMt_nil mt f

theorem leaseTTLsMt_sub {mt : w64} {T T' : LeaseTable} {f : w64 → w64} (h : leaseTTLsMt mt T f)
    (hs : ∀ p ∈ T', p ∈ T) : leaseTTLsMt mt T' f := fun p hp => h p (hs p hp)

theorem leaseTTLsMt_congr {mt : w64} {T : LeaseTable} {f f' : w64 → w64} (h : leaseTTLsMt mt T f)
    (he : ∀ id ∈ T.ids, f' id = f id) : leaseTTLsMt mt T f' := fun p hp => by
  rw [he p.1 (List.mem_map.2 ⟨p, hp, rfl⟩)]; exact h p hp

/-- **A grant of `id` with TTL `ttl` succeeds at the table `lt`** (unit T3, L3a, 2026-10-26;
`lessor.Grant`): the id is not `NoLease` (`ErrLeaseNotFound`), the TTL at most `MaxLeaseTTL`
(`ErrLeaseTTLTooLarge`), the id not live (`ErrLeaseExists`). -/
def leaseGrantOk (lt : LeaseTable) (id ttl : w64) : Prop :=
  id ≠ W64 0 ∧ sint.Z ttl ≤ maxLeaseTTL ∧ id ∉ lt.ids

instance (lt : LeaseTable) (id ttl : w64) : Decidable (leaseGrantOk lt id ttl) := by
  unfold leaseGrantOk; infer_instance

/-- A put's lease is set and not in the table (`ErrLeaseNotFound`, the request rejected). -/
def leaseMissingIn (lt : LeaseTable) (l : w64) : Prop := l ≠ W64 0 ∧ l ∉ lt.ids

instance (lt : LeaseTable) (l : w64) : Decidable (leaseMissingIn lt l) := by
  unfold leaseMissingIn; infer_instance

/-- **A revocation's deletions** (unit T3): every key attached to `id`, in key order (the
lessor's `Revoke` sorts its item set; the state is sorted by key). -/
def revokeChanges (s : List EtcdKv) (id : w64) : List mvcc.Change :=
  (s.filter (fun v => v.lease = id)).map fun v => .del v.key

open Classical in
/-- **The backend's effect on the log**, deterministically (`apply.backendStep`'s outcome for a
plain request), at the lease table `lt` (unit T3, L3a): a put naming a lease not in the table, or
not finding the previous key-value an ignore flag needs, is rejected, else its change appended; a
delete commits its range's deletions; a transaction whose path does not find a previous key-value
it needs or names a lease not in the table is rejected (`checkTxn`), else the server's run
committed; a revocation of a live lease deletes its keys at one revision. -/
def backendLog (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log) : mvcc.Log :=
  match apply.dispatchKind rq with
  | .put =>
      match rq.put with
      | some op =>
        if leaseMissingIn lt op.leaseID then log
        else if txn.needsPrev op && (mvcc.findKey op.key (mvcc.stateAfter log)).isNone then log
        else log ++ [[txn.putChangeOf op (mvcc.findKey op.key (mvcc.stateAfter log))]]
      | none => log
  | .deleteRange =>
      match rq.deleteRange with
      | some op => mvcc.commitLog log (txn.delChanges (mvcc.stateAfter log) op)
      | none => log
  | .txn =>
      match rq.txn with
      | some t =>
        if txn.PathsIgnOk (mvcc.stateAfter log) (t.branch (txn.txnOk (mvcc.stateAfter log) t)) ∧
            txn.PathsLeaseOk (mvcc.stateAfter log) lt.ids
              (t.branch (txn.txnOk (mvcc.stateAfter log) t)) then
          mvcc.commitLog log (txn.srvRunTxn (W64 (log.length : Int)) (mvcc.stateAfter log) t).2.1
        else log
      | none => log
  | .leaseRevoke =>
      match rq.leaseRevoke with
      | some id =>
        if id ∈ lt.ids then mvcc.commitLog log (revokeChanges (mvcc.stateAfter log) id) else log
      | none => log
  | _ => log

open Classical in
/-- **The backend's effect on the lease table** (unit T3, L3a): a grant that succeeds
(`leaseGrantOk`) appends its lease, a revocation of a live lease removes it; nothing else changes
it (it does not depend on the log). -/
def backendTable (rq : apply.IRRModel) (lt : LeaseTable) : LeaseTable :=
  match apply.dispatchKind rq with
  | .leaseGrant =>
      match rq.leaseGrant with
      | some g => if leaseGrantOk lt g.id g.ttl then lt ++ [(g.id, g.ttl)] else lt
      | none => lt
  | .leaseRevoke =>
      match rq.leaseRevoke with
      | some id => if id ∈ lt.ids then lt.filter (fun p => p.1 ≠ id) else lt
      | none => lt
  | _ => lt

/-- A request the generic proofs cover changes no table (unit T3, L3a: `plainCover` admits no
lease kind). -/
theorem backendTable_plain (rq : apply.IRRModel) (lt : LeaseTable) (hp : plainCover rq) :
    backendTable rq lt = lt := by
  unfold backendTable
  split
  · rename_i hk; unfold plainCover at hp; rw [hk] at hp; exact hp.elim
  · rename_i hk; unfold plainCover at hp; rw [hk] at hp; exact hp.elim
  · rfl

/-- **The chain's effect on the log**, deterministically: the corrupt and capped layers reject
what they always reject (the capped layer a transaction with a put too, `apply.cappedRefuses`: its `Cost`
is positive, for a request that fits, `apply.rqTxnFits`, which `rqOk .txn` asks); the auth layer lets everything through (auth disabled); the quota layer
changes no log. -/
def chainLog : apply.Chain → apply.IRRModel → LeaseTable → mvcc.Log → mvcc.Log
  | .backend, rq, lt, log => backendLog lt rq log
  | .corrupt c, rq, lt, log =>
      if apply.corruptRejects (apply.dispatchKind rq) then log else chainLog c rq lt log
  | .capped c, rq, lt, log =>
      -- (#89 step 3, G2) a transaction with a put too (`cappedRejectsRq`; was `cappedRejects` of the kind only)
      if apply.cappedRefuses rq then log else chainLog c rq lt log
  | .auth _ c, rq, lt, log => chainLog c rq lt log
  | .quota c, rq, lt, log => chainLog c rq lt log

/-- **The chain's effect on the lease table** (unit T3, L3a), as `chainLog`'s on the log. -/
def chainTable : apply.Chain → apply.IRRModel → LeaseTable → LeaseTable
  | .backend, rq, lt => backendTable rq lt
  | .corrupt c, rq, lt =>
      if apply.corruptRejects (apply.dispatchKind rq) then lt else chainTable c rq lt
  | .capped c, rq, lt =>
      if apply.cappedRefuses rq then lt else chainTable c rq lt
  | .auth _ c, rq, lt => chainTable c rq lt
  | .quota c, rq, lt => chainTable c rq lt

/-- **`dispatch(rq, v3)`'s effect on the log**, deterministically (`apply.dispatchStep`). -/
def dispatchLog (c : apply.Chain) (rq : apply.IRRModel) (v3 : Bool) (lt : LeaseTable)
    (log : mvcc.Log) : mvcc.Log :=
  if apply.preV3Kind (apply.dispatchKind rq) = true ∨ v3 = false then log
  else if apply.storeKind (apply.dispatchKind rq) = true then chainLog c rq lt log
  else log

/-- **`dispatch(rq, v3)`'s effect on the lease table** (unit T3, L3a): a grant is dispatched to the
chain too (`applyV3.LeaseGrant`), though not a store kind (it changes no log). -/
def dispatchTable (c : apply.Chain) (rq : apply.IRRModel) (v3 : Bool) (lt : LeaseTable) :
    LeaseTable :=
  if apply.preV3Kind (apply.dispatchKind rq) = true ∨ v3 = false then lt
  else chainTable c rq lt

/-- **An entry's effect on the log**, from the consistent index `c₀` with the chain `ch`: a normal
entry with data that decodes is dispatched (`v3` iff above `c₀`); nothing else changes the log.
(Unit T3, L3a) At the lease table `lt`. -/
def kvEntry (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log) (m : EntryModel) :
    mvcc.Log :=
  if m.typ = W32 0 then
    if m.data = [] then log
    else match apply.irrDecode m.data with
      | some rq => dispatchLog ch rq (decide (uint.Z c₀ < uint.Z m.index)) lt log
      | none => log
  else log

/-- **An entry's effect on the lease table** (unit T3, L3a), as `kvEntry`'s on the log. -/
def kvTable (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (m : EntryModel) : LeaseTable :=
  if m.typ = W32 0 then
    if m.data = [] then lt
    else match apply.irrDecode m.data with
      | some rq => dispatchTable ch rq (decide (uint.Z c₀ < uint.Z m.index)) lt
      | none => lt
  else lt

/-- **An entry's effect on the log and the lease table** (unit T3, L3a). -/
def kvEntrySt (c₀ : w64) (ch : apply.Chain) (s : mvcc.Log × LeaseTable) (m : EntryModel) :
    mvcc.Log × LeaseTable :=
  (kvEntry c₀ ch s.2 s.1 m, kvTable c₀ ch s.2 m)

/-- **The lease table of a raft log** `A` from the table `lt₀` (unit T3, L3a). -/
def kvTableOf (c₀ : w64) (ch : apply.Chain) (lt₀ : LeaseTable) (A : List EntryModel) : LeaseTable :=
  A.foldl (kvTable c₀ ch) lt₀

/-- **The model of a raft log** `A`, the log and the lease table, from `s₀` (unit T3, L3a). -/
def kvRaftSt (c₀ : w64) (ch : apply.Chain) (s₀ : mvcc.Log × LeaseTable) (A : List EntryModel) :
    mvcc.Log × LeaseTable :=
  A.foldl (kvEntrySt c₀ ch) s₀

/-- **The KV model of a raft log** `A` (the entries after the start index), from the log `log₀`
at the start (the snapshot's), the consistent index `c₀` and the chain `ch`; (unit T3, L3a) each
entry at the lease table of the entries before it, from the empty table (the lessor `NewLessor`
gives has no lease). -/
def kvRaftOf (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) (A : List EntryModel) : mvcc.Log :=
  (kvRaftSt c₀ ch (log₀, []) A).1

/-- **The value of `k`** in the state after `log`. -/
def kvVal (log : mvcc.Log) (k : GoString) : Option GoString :=
  (mvcc.findKey k (mvcc.stateAfter log)).map EtcdKv.value

theorem kvRaftSt_nil (c₀ : w64) (ch : apply.Chain) (s₀ : mvcc.Log × LeaseTable) :
    kvRaftSt c₀ ch s₀ [] = s₀ := rfl

theorem kvRaftSt_append (c₀ : w64) (ch : apply.Chain) (s₀ : mvcc.Log × LeaseTable)
    (A B : List EntryModel) :
    kvRaftSt c₀ ch s₀ (A ++ B) = kvRaftSt c₀ ch (kvRaftSt c₀ ch s₀ A) B := by
  unfold kvRaftSt; exact List.foldl_append

theorem kvRaftSt_snoc (c₀ : w64) (ch : apply.Chain) (s₀ : mvcc.Log × LeaseTable)
    (A : List EntryModel) (m : EntryModel) :
    kvRaftSt c₀ ch s₀ (A ++ [m]) = kvEntrySt c₀ ch (kvRaftSt c₀ ch s₀ A) m := by
  rw [kvRaftSt_append]; rfl

/-- The model's table is the entries' table (it does not depend on the log). -/
theorem kvRaftSt_snd (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ s₀ : mvcc.Log × LeaseTable, (kvRaftSt c₀ ch s₀ A).2 = kvTableOf c₀ ch s₀.2 A := by
  induction A with
  | nil => intro s₀; rfl
  | cons m A ih => intro s₀; exact ih (kvEntrySt c₀ ch s₀ m)

theorem kvTableOf_snoc (c₀ : w64) (ch : apply.Chain) (lt₀ : LeaseTable) (A : List EntryModel)
    (m : EntryModel) : kvTableOf c₀ ch lt₀ (A ++ [m]) = kvTable c₀ ch (kvTableOf c₀ ch lt₀ A) m := by
  unfold kvTableOf; rw [List.foldl_append]; rfl

theorem kvRaftOf_nil (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) : kvRaftOf c₀ ch log₀ [] = log₀ := rfl

/-- **An entry's step on the model** (unit T3, L3a: at the table of the entries before it). -/
theorem kvRaftOf_snoc (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) (A : List EntryModel)
    (m : EntryModel) :
    kvRaftOf c₀ ch log₀ (A ++ [m]) = kvEntry c₀ ch (kvTableOf c₀ ch [] A) (kvRaftOf c₀ ch log₀ A) m := by
  unfold kvRaftOf
  rw [kvRaftSt_snoc, ← kvRaftSt_snd c₀ ch A (log₀, [])]
  rfl

/-! ## Shape: at most one revision per entry -/

theorem commitLog_grow (log : mvcc.Log) (pend : List mvcc.Change) :
    mvcc.commitLog log pend = log ∨ ∃ cs, mvcc.commitLog log pend = log ++ [cs] := by
  unfold mvcc.commitLog
  split
  · left; rfl
  · right; exact ⟨_, rfl⟩

theorem backendLog_grow (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log) :
    backendLog lt rq log = log ∨ ∃ cs, backendLog lt rq log = log ++ [cs] := by
  unfold backendLog
  split
  · split
    · split
      · left; rfl
      · split
        · left; rfl
        · right; exact ⟨_, rfl⟩
    · left; rfl
  · split
    · exact commitLog_grow _ _
    · left; rfl
  · split
    · split
      · exact commitLog_grow _ _
      · left; rfl
    · left; rfl
  · split
    · split
      · exact commitLog_grow _ _
      · left; rfl
    · left; rfl
  · left; rfl

theorem chainLog_grow : ∀ (c : apply.Chain) (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log),
    chainLog c rq lt log = log ∨ ∃ cs, chainLog c rq lt log = log ++ [cs]
  | .backend, rq, lt, log => backendLog_grow lt rq log
  | .corrupt c, rq, lt, log => by
    simp only [chainLog]; split
    · left; rfl
    · exact chainLog_grow c rq lt log
  | .capped c, rq, lt, log => by
    simp only [chainLog]; split
    · left; rfl
    · exact chainLog_grow c rq lt log
  | .auth _ c, rq, lt, log => by simp only [chainLog]; exact chainLog_grow c rq lt log
  | .quota c, rq, lt, log => by simp only [chainLog]; exact chainLog_grow c rq lt log

theorem dispatchLog_grow (c : apply.Chain) (rq : apply.IRRModel) (v3 : Bool) (lt : LeaseTable)
    (log : mvcc.Log) :
    dispatchLog c rq v3 lt log = log ∨ ∃ cs, dispatchLog c rq v3 lt log = log ++ [cs] := by
  unfold dispatchLog
  split
  · left; rfl
  · split
    · exact chainLog_grow c rq lt log
    · left; rfl

/-- **An entry appends at most one revision.** -/
theorem kvEntry_grow (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) :
    kvEntry c₀ ch lt log m = log ∨ ∃ cs, kvEntry c₀ ch lt log m = log ++ [cs] := by
  unfold kvEntry
  split
  · split
    · left; rfl
    · split
      · exact dispatchLog_grow _ _ _ _ _
      · left; rfl
  · left; rfl

theorem kvEntry_prefix (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) : log <+: kvEntry c₀ ch lt log m := by
  rcases kvEntry_grow c₀ ch lt log m with h | ⟨cs, h⟩
  · rw [h]; exact List.prefix_refl _
  · rw [h]; exact List.prefix_append _ _

theorem kvRaftSt_extends (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ s₀ : mvcc.Log × LeaseTable, s₀.1 <+: (kvRaftSt c₀ ch s₀ A).1 := by
  induction A with
  | nil => intro s₀; exact List.prefix_refl _
  | cons m A ih =>
    intro s₀
    exact (kvEntry_prefix c₀ ch s₀.2 s₀.1 m).trans (ih (kvEntrySt c₀ ch s₀ m))

theorem kvRaftOf_extends (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) (A : List EntryModel) :
    log₀ <+: kvRaftOf c₀ ch log₀ A :=
  kvRaftSt_extends c₀ ch A (log₀, [])

/-- **The model grows with the raft log.** -/
theorem kvRaftOf_prefix (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) (A B : List EntryModel)
    (h : A <+: B) : kvRaftOf c₀ ch log₀ A <+: kvRaftOf c₀ ch log₀ B := by
  obtain ⟨D, rfl⟩ := h
  unfold kvRaftOf
  rw [kvRaftSt_append]
  exact kvRaftSt_extends _ _ _ _

/-- (2026-11-05, H-rr1) **The model grows by at most one revision per entry.** -/
theorem kvRaftSt_length_le (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ s₀ : mvcc.Log × LeaseTable, (kvRaftSt c₀ ch s₀ A).1.length ≤ s₀.1.length + A.length := by
  induction A with
  | nil => intro s₀; simp [kvRaftSt_nil]
  | cons m A ih =>
    intro s₀
    have h := ih (kvEntrySt c₀ ch s₀ m)
    have hk : kvRaftSt c₀ ch s₀ (m :: A) = kvRaftSt c₀ ch (kvEntrySt c₀ ch s₀ m) A := rfl
    have hfst : (kvEntrySt c₀ ch s₀ m).1 = kvEntry c₀ ch s₀.2 s₀.1 m := rfl
    rw [hk]
    rcases kvEntry_grow c₀ ch s₀.2 s₀.1 m with he | ⟨cs, he⟩
    · rw [hfst, he] at h; simp only [List.length_cons]; omega
    · rw [hfst, he] at h; simp only [List.length_append, List.length_singleton] at h
      simp only [List.length_cons]; omega

/-- (2026-11-05, H-rr1) **The KV model of a raft log** is at most one revision per entry past the
start log. -/
theorem kvRaftOf_length_le (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log) (A : List EntryModel) :
    (kvRaftOf c₀ ch log₀ A).length ≤ log₀.length + A.length :=
  kvRaftSt_length_le c₀ ch A (log₀, [])


/-! ## A plain put's and a write-free request's effect on the values -/

section putValues
open mvcc

end putValues

/-- **A write kind**: a put, a delete or a transaction (2026-10-15, unit T2: a transaction too);
(unit T3, L3a) a lease's grant or revocation (the table, and a revocation's deletions). -/
def writeKind (k : apply.ReqKind) : Prop :=
  k = .put ∨ k = .deleteRange ∨ k = .txn ∨ k = .leaseGrant ∨ k = .leaseRevoke

/-- A request that is no write changes no log through any chain. -/
theorem chainLog_nonwrite (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log)
    (hk : ¬ writeKind (apply.dispatchKind rq)) :
    ∀ c : apply.Chain, chainLog c rq lt log = log := by
  intro c
  unfold writeKind at hk
  induction c with
  | backend =>
    simp only [chainLog, backendLog]
    split
    · rename_i hk'; exact absurd (Or.inl hk') hk
    · rename_i hk'; exact absurd (Or.inr (Or.inl hk')) hk
    · rename_i hk'; exact absurd (Or.inr (Or.inr (Or.inl hk'))) hk
    · rename_i hk'; exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hk')))) hk
    · rfl
  | corrupt c ih => simp only [chainLog]; split <;> simp [ih]
  | capped c ih => simp only [chainLog]; split <;> simp [ih]
  | auth _ c ih => simp only [chainLog]; exact ih
  | quota c ih => simp only [chainLog]; exact ih

/-- A request that is no write changes no table through any chain. -/
theorem chainTable_nonwrite (rq : apply.IRRModel) (lt : LeaseTable)
    (hk : ¬ writeKind (apply.dispatchKind rq)) :
    ∀ c : apply.Chain, chainTable c rq lt = lt := by
  intro c
  unfold writeKind at hk
  induction c with
  | backend =>
    simp only [chainTable, backendTable]
    split
    · rename_i hk'; exact absurd (Or.inr (Or.inr (Or.inr (Or.inl hk')))) hk
    · rename_i hk'; exact absurd (Or.inr (Or.inr (Or.inr (Or.inr hk')))) hk
    · rfl
  | corrupt c ih => simp only [chainTable]; split <;> simp [ih]
  | capped c ih => simp only [chainTable]; split <;> simp [ih]
  | auth _ c ih => simp only [chainTable]; exact ih
  | quota c ih => simp only [chainTable]; exact ih

/-- **A write-free entry keeps the model** (an empty entry, a conf change, or a request that is
no write). -/
theorem kvEntry_nonwrite (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    kvEntry c₀ ch lt log e = log := by
  unfold kvEntry
  split
  · rename_i ht
    split
    · rfl
    · rename_i hd
      split
      · rename_i rq hdec
        rcases h with h | h | h
        · exact absurd h hd
        · exact absurd ht h
        · unfold dispatchLog
          split
          · rfl
          · split
            · exact chainLog_nonwrite rq lt log (h rq hdec) ch
            · rfl
      · rfl
  · rfl

/-- **A write-free entry keeps the table** (unit T3, L3a). -/
theorem kvTable_nonwrite (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    kvTable c₀ ch lt e = lt := by
  unfold kvTable
  split
  · rename_i ht
    split
    · rfl
    · rename_i hd
      split
      · rename_i rq hdec
        rcases h with h | h | h
        · exact absurd h hd
        · exact absurd ht h
        · unfold dispatchTable
          split
          · rfl
          · exact chainTable_nonwrite rq lt (h rq hdec) ch
      · rfl
  · rfl

/-- **`dispatch` through the base chain, with `v3`, is the backend's** (whatever the kind: the
pre-v3 kinds and the kinds the chain does not run change no log, as the backend's model). -/
theorem dispatchLog_base (rq : apply.IRRModel) (lt : LeaseTable) (log : mvcc.Log) :
    dispatchLog (apply.alarmChain false false false) rq true lt log = backendLog lt rq log := by
  have hb : chainLog (apply.alarmChain false false false) rq lt log = backendLog lt rq log := by
    simp only [apply.alarmChain, apply.baseChain, Bool.false_eq_true, ↓reduceIte, chainLog]
  have hnw : ¬ writeKind (apply.dispatchKind rq) → backendLog lt rq log = log := by
    intro hk
    have := chainLog_nonwrite rq lt log hk .backend
    simpa only [chainLog] using this
  unfold dispatchLog
  rw [hb]
  split
  · rename_i h
    rcases h with h | h
    · rw [hnw]
      unfold writeKind
      intro hk; rcases hk with hk | hk | hk | hk | hk <;> rw [hk] at h <;> cases h
    · cases h
  · split
    · rfl
    · rename_i _ h
      unfold backendLog
      split <;> first | rfl | (rename_i hk; rw [hk] at h; exact absurd rfl h)

/-- **`dispatch`'s table through the base chain, with `v3`, is the backend's** (unit T3, L3a). -/
theorem dispatchTable_base (rq : apply.IRRModel) (lt : LeaseTable) :
    dispatchTable (apply.alarmChain false false false) rq true lt = backendTable rq lt := by
  have hb : chainTable (apply.alarmChain false false false) rq lt = backendTable rq lt := by
    simp only [apply.alarmChain, apply.baseChain, Bool.false_eq_true, ↓reduceIte, chainTable]
  unfold dispatchTable
  rw [hb]
  split
  · rename_i h
    rcases h with h | h
    · unfold backendTable
      split <;> first | rfl | (rename_i hk; rw [hk] at h; cases h)
    · cases h
  · rfl

/-- **An entry above the consistent index, through the base chain**: its request's backend log
(2026-10-15, unit T2; it was `kvEntry_put`, for a put). -/
theorem kvEntry_base (c₀ : w64) (lt : LeaseTable) (log : mvcc.Log) (e : EntryModel)
    (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z c₀ < uint.Z e.index) :
    kvEntry c₀ (apply.alarmChain false false false) lt log e = backendLog lt rq log := by
  unfold kvEntry
  rw [if_pos ht, if_neg hd, hdec]
  simp only
  rw [decide_eq_true hidx]
  exact dispatchLog_base rq lt log

/-- A covered request changes no table through any chain (unit T3, L3a). -/
theorem chainTable_plain (rq : apply.IRRModel) (lt : LeaseTable) (hp : plainCover rq) :
    ∀ c : apply.Chain, chainTable c rq lt = lt := by
  intro c
  induction c with
  | backend => exact backendTable_plain rq lt hp
  | corrupt c ih => simp only [chainTable]; split <;> simp [ih]
  | capped c ih => simp only [chainTable]; split <;> simp [ih]
  | auth _ c ih => simp only [chainTable]; exact ih
  | quota c ih => simp only [chainTable]; exact ih

/-- A plain entry changes no table (unit T3, L3a: until lease requests are admitted, the committed
log's table stays empty). -/
theorem kvTable_plain (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (m : EntryModel)
    (hp : plainEntry m) : kvTable c₀ ch lt m = lt := by
  unfold kvTable
  split
  · rename_i ht
    split
    · rfl
    · rename_i hd
      split
      · rename_i rq hdec
        unfold dispatchTable
        split
        · rfl
        · exact chainTable_plain rq lt (hp ht hd rq hdec).1 ch
      · rfl
  · rfl

/-- A compaction is no write (M2's apply side). -/
theorem compactPropOk_nonwrite (rq : apply.IRRModel) (h : compactPropOk rq) :
    ¬ writeKind (apply.dispatchKind rq) := by
  rw [h.1.1]
  unfold writeKind
  simp

/-- A lease-primary claim is no write. -/
theorem primaryPropOk_nonwrite (rq : apply.IRRModel) (h : primaryPropOk rq) :
    ¬ writeKind (apply.dispatchKind rq) := by
  rw [h.1]
  unfold writeKind
  intro h'
  rcases h' with h' | h' | h' | h' | h' <;> cases h'

/-- An alarm request is no write. -/
theorem alarmPropOk_nonwrite (rq : apply.IRRModel) (h : alarmPropOk rq) :
    ¬ writeKind (apply.dispatchKind rq) := by
  rw [h.1]
  unfold writeKind
  intro h'
  rcases h' with h' | h' | h' | h' | h' <;> cases h'

/-- **An entry plain in the mode changes no table** (a compaction is no write). -/
theorem kvTable_plainM (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable)
    (m : EntryModel) (hp : plainEntryM .none m) : kvTable c₀ ch lt m = lt := by
  unfold kvTable
  split
  · rename_i ht
    split
    · rfl
    · rename_i hd
      split
      · rename_i rq hdec
        unfold dispatchTable
        split
        · rfl
        · rcases plainEntryM_lg_false m hp ht hd rq hdec with h | h | h | h
          · exact chainTable_plain rq lt h.1 ch
          · exact chainTable_nonwrite rq lt (compactPropOk_nonwrite rq h) ch
          · exact chainTable_nonwrite rq lt (primaryPropOk_nonwrite rq h) ch
          · exact chainTable_nonwrite rq lt (alarmPropOk_nonwrite rq h) ch
      · rfl
  · rfl

/-- A log plain in the mode changes no table. -/
theorem kvTableOf_plainM (c₀ : w64) (ch : apply.Chain) (A : List EntryModel)
    (hp : plainLogM .none A) : ∀ lt, kvTableOf c₀ ch lt A = lt := by
  induction A with
  | nil => intro lt; rfl
  | cons m A ih =>
    intro lt
    show kvTableOf c₀ ch (kvTable c₀ ch lt m) A = lt
    rw [kvTable_plainM c₀ ch lt m (hp m (List.mem_cons_self ..))]
    exact ih (fun m' hm' => hp m' (List.mem_cons_of_mem _ hm')) lt

/-- A plain log changes no table. -/
theorem kvTableOf_plain (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) (hp : plainLog A) :
    ∀ lt, kvTableOf c₀ ch lt A = lt :=
  kvTableOf_plainM c₀ ch A (plainLogM_of .none A hp)

/-- **An entry's table above the consistent index, through the base chain**: its request's
backend table (unit T3, L3a). -/
theorem kvTable_base (c₀ : w64) (lt : LeaseTable) (e : EntryModel) (rq : apply.IRRModel)
    (ht : e.typ = W32 0) (hd : e.data ≠ []) (hdec : apply.irrDecode e.data = some rq)
    (hidx : uint.Z c₀ < uint.Z e.index) :
    kvTable c₀ (apply.alarmChain false false false) lt e = backendTable rq lt := by
  unfold kvTable
  rw [if_pos ht, if_neg hd, hdec]
  simp only
  rw [decide_eq_true hidx]
  exact dispatchTable_base rq lt

/-! ## etcd's KV state, at every revision it keeps (D47, 2026-10-25; D46 kept a store per revision)

The abstract state of etcd's KV as its clients see it (`KVState`), as etcd's mvcc keeps it: the
store at the compaction revision (`base`, a finite map from keys to their records, `KVStore`,
`KVStore.lean`) and, for each later revision, its changes in order (`changes`; mvcc's key bucket
records each change at its own revision `(main, sub)`, and a watch's events are those records:
`watchableStoreTxnWrite.End`, `kvsToEvents`). The store at a revision is computed from them
(`KVState.at`: the changes applied in order from the base, as `mvcc.stateAt` does). A write adds
the next revision's changes (`KVState.commit`); a compaction would raise `compacted` and fold the
dropped revisions into `base` (not in the server's model yet: the server's state has
`compacted = 0`). The current store's key-values sorted by key (`σ.kvs`) are what the range
semantics read (`txn.srvRangeOk`, `mvcc.findKey`, ...). A log's state is `kvStateOf` (its first
revision's store, then its later revisions' changes); an operation's effect on it is `kvOpStep` (a
read's the identity, a rejected request's too), a function of the state, which the backend's log
follows (`kvStateOf_backendLog`). -/

/-- **etcd's KV at every revision it keeps** (see the section header). -/
structure KVState where
  /-- the compaction revision: the earliest revision the state keeps -/
  compacted : Nat
  /-- the store at revision `compacted` -/
  base : KVStore
  /-- the changes of revisions `compacted + 1`, ..., the current one, each revision's in order -/
  changes : List (List mvcc.Change)
  /-- (unit T3) the lessor's table -/
  leases : LeaseTable := []

/-- **The key-values after the revisions `l`**, applied in order from `s`, the first of them
revision `r0 + 1` (`mvcc.stateAfter`'s step: each revision's changes at its own revision). -/
def runFrom (r0 : Nat) (s : List EtcdKv) : List (List mvcc.Change) → List EtcdKv
  | [] => s
  | cs :: l => runFrom (r0 + 1) (mvcc.applyChanges (W64 ((r0 + 1 : Nat) : Int)) s cs) l

/-- **The current revision.** -/
def KVState.rev (σ : KVState) : Nat := σ.compacted + σ.changes.length

/-- **The store at revision `r`** (one of `compacted`, ..., `rev`; empty below `compacted`, the
current store above `rev`): the base with the changes of the revisions up to `r`. -/
def KVState.at (σ : KVState) (r : Nat) : KVStore :=
  if r < σ.compacted then ∅
  else storeOf (runFrom σ.compacted σ.base.kvs (σ.changes.take (r - σ.compacted)))

/-- **The changes of revision `r`** (one of `compacted + 1`, ..., `rev`; none outside), in order. -/
def KVState.changesAt (σ : KVState) (r : Nat) : List mvcc.Change :=
  if r ≤ σ.compacted then [] else (σ.changes[r - σ.compacted - 1]?).getD []

/-- **The store at the current revision.** -/
def KVState.store (σ : KVState) : KVStore := σ.at σ.rev

/-- **The current store's key-values, sorted by key** (what the range semantics read). -/
def KVState.kvs (σ : KVState) : List EtcdKv := σ.store.kvs

/-- **The revision a range reads in the state `σ`**: the one asked, or (`rev ≤ 0`) the current. -/
def KVState.readRev (σ : KVState) (rev : w64) : Nat :=
  if sint.Z rev ≤ 0 then σ.rev else sint.nat rev

/-- The store at the current revision is the current store. -/
theorem KVState.at_rev (σ : KVState) : σ.at σ.rev = σ.store := rfl

theorem runFrom_sorted (r0 : Nat) (l : List (List mvcc.Change)) :
    ∀ {s : List EtcdKv}, s.Pairwise etcdKvLess → (runFrom r0 s l).Pairwise etcdKvLess := by
  induction l generalizing r0 with
  | nil => intro s hs; exact hs
  | cons cs l ih => intro s hs; exact ih (r0 + 1) (mvcc.applyChanges_sorted _ cs hs)

theorem runFrom_append (r0 : Nat) (s : List EtcdKv) (l : List (List mvcc.Change))
    (cs : List mvcc.Change) :
    runFrom r0 s (l ++ [cs]) =
      mvcc.applyChanges (W64 ((r0 + l.length + 1 : Nat) : Int)) (runFrom r0 s l) cs := by
  induction l generalizing r0 s with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, runFrom, ih, List.length_cons]
    congr 3
    omega

/-- The key-values of the store at `r` are the changes up to `r` applied to the base's. -/
theorem KVState.at_kvs (σ : KVState) (r : Nat) (hr : σ.compacted ≤ r) :
    (σ.at r).kvs = runFrom σ.compacted σ.base.kvs (σ.changes.take (r - σ.compacted)) := by
  unfold KVState.at
  rw [if_neg (by omega), kvs_storeOf _ (runFrom_sorted _ _ (KVStore.kvs_sorted _))]

theorem KVState.kvs_eq (σ : KVState) : σ.kvs = runFrom σ.compacted σ.base.kvs σ.changes := by
  unfold KVState.kvs KVState.store
  rw [KVState.at_kvs σ σ.rev (by unfold KVState.rev; omega),
    List.take_of_length_le (by unfold KVState.rev; omega)]

/-- **The state of a log**: its first revision's store, then each later revision's changes, none
compacted; its current revision the log's last (`log.length - 1`: a read at `log` answers it);
(unit T3, L3a) the lease table `lt` (none by default). -/
def kvStateOf (l : mvcc.Log) (lt : LeaseTable := []) : KVState :=
  { compacted := 0, base := storeOf (mvcc.stateAt l 0), changes := l.drop 1, leases := lt }

/-- A write's commit of the changes `cs` at the next revision (none if it changed nothing:
`mvcc.commitLog`'s); the lease table unchanged. -/
def KVState.commit (σ : KVState) (cs : List mvcc.Change) : KVState :=
  if cs = [] then σ else { σ with changes := σ.changes ++ [cs] }

theorem KVState.kvs_sorted (σ : KVState) : σ.kvs.Pairwise etcdKvLess := KVStore.kvs_sorted _

theorem kvStateOf_rev (l : mvcc.Log) {lt : LeaseTable} : (kvStateOf l lt).rev = l.length - 1 := by
  simp [kvStateOf, KVState.rev]

theorem kvStateOf_compacted (l : mvcc.Log) {lt : LeaseTable} : (kvStateOf l lt).compacted = 0 := rfl

/-- The log's states, revision by revision from `i`, are the changes of its later revisions
applied in order. -/
theorem runFrom_stateAt (l : mvcc.Log) :
    ∀ (k i : Nat), i + k ≤ l.length - 1 →
      runFrom i (mvcc.stateAt l i) ((l.drop (i + 1)).take k) = mvcc.stateAt l (i + k)
  | 0, i, _ => by simp [runFrom]
  | k + 1, i, h => by
    have hi : i + 1 < l.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons]
    simp only [runFrom]
    have hs : mvcc.stateAt l (i + 1) =
        mvcc.applyChanges (W64 ((i + 1 : Nat) : Int)) (mvcc.stateAt l i) l[i + 1] := by
      unfold mvcc.stateAt
      rw [List.take_add_one (i := i + 1), List.getElem?_eq_getElem hi, Option.toList_some,
        mvcc.stateAfter_append, List.length_take, Nat.min_eq_left (by omega)]
    rw [← hs, runFrom_stateAt l k (i + 1) (by omega)]
    congr 1
    omega

/-- The store at revision `r` of a log's state (`r` at most its last). -/
theorem kvStateOf_at (l : mvcc.Log) {lt : LeaseTable} (r : Nat) (hr : r ≤ l.length - 1) :
    (kvStateOf l lt).at r = storeOf (mvcc.stateAt l r) := by
  unfold kvStateOf KVState.at
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
  rw [kvs_storeOf _ (mvcc.stateAt_sorted l 0)]
  have := runFrom_stateAt l r 0 (by omega)
  simp only [Nat.zero_add] at this
  rw [this]

/-- Revision `r`'s key-values of a log's state are the log's state at `r`. -/
theorem kvStateOf_at_kvs (l : mvcc.Log) {lt : LeaseTable} (r : Nat) (hr : r ≤ l.length - 1) :
    ((kvStateOf l lt).at r).kvs = mvcc.stateAt l r := by
  rw [kvStateOf_at l r hr, kvs_storeOf _ (mvcc.stateAt_sorted l r)]

theorem kvStateOf_store (l : mvcc.Log) {lt : LeaseTable} : (kvStateOf l lt).store = storeOf (mvcc.stateAfter l) := by
  unfold KVState.store
  rw [kvStateOf_rev, kvStateOf_at l _ (Nat.le_refl _), mvcc.stateAt_last]

theorem kvStateOf_kvs (l : mvcc.Log) {lt : LeaseTable} : (kvStateOf l lt).kvs = mvcc.stateAfter l := by
  unfold KVState.kvs
  rw [kvStateOf_store, kvs_storeOf _ (mvcc.stateAfter_sorted l)]

/-- Revision `r`'s changes in a log's state are the log's (`r` a later revision). -/
theorem kvStateOf_changesAt (l : mvcc.Log) {lt : LeaseTable} (r : Nat) (h0 : 0 < r) :
    (kvStateOf l lt).changesAt r = l.getD r [] := by
  unfold kvStateOf KVState.changesAt
  simp only
  rw [if_neg (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD]
  congr 2
  omega

theorem KVState.commit_nil (σ : KVState) : σ.commit [] = σ := by
  simp [KVState.commit]

theorem KVState.commit_rev (σ : KVState) (cs : List mvcc.Change) (h : cs ≠ []) :
    (σ.commit cs).rev = σ.rev + 1 := by
  simp only [KVState.commit, h, ↓reduceIte, KVState.rev, List.length_append, List.length_singleton]
  omega

theorem KVState.commit_kvs (σ : KVState) (cs : List mvcc.Change) (h : cs ≠ []) :
    (σ.commit cs).kvs = mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs cs := by
  rw [KVState.kvs_eq, KVState.kvs_eq]
  simp only [KVState.commit, h, ↓reduceIte]
  rw [runFrom_append]
  rfl

theorem KVState.commit_store (σ : KVState) (cs : List mvcc.Change) (h : cs ≠ []) :
    (σ.commit cs).store = storeOf (mvcc.applyChanges (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs cs) := by
  rw [← KVState.commit_kvs σ cs h, KVState.kvs, storeOf_kvs]

theorem KVState.commit_compacted (σ : KVState) (cs : List mvcc.Change) :
    (σ.commit cs).compacted = σ.compacted := by
  unfold KVState.commit; split <;> rfl

/-- A commit keeps the earlier revisions. -/
theorem KVState.commit_at (σ : KVState) (cs : List mvcc.Change) (r : Nat) (hr : r ≤ σ.rev) :
    (σ.commit cs).at r = σ.at r := by
  unfold KVState.commit
  split
  · rfl
  · unfold KVState.at
    simp only
    split
    · rfl
    · have : r - σ.compacted ≤ σ.changes.length := by unfold KVState.rev at hr; omega
      rw [List.take_append_of_le_length this]

/-- A commit keeps the earlier revisions' changes. -/
theorem KVState.commit_changesAt (σ : KVState) (cs : List mvcc.Change) (r : Nat) (hr : r ≤ σ.rev) :
    (σ.commit cs).changesAt r = σ.changesAt r := by
  unfold KVState.commit
  split
  · rfl
  · unfold KVState.changesAt
    simp only
    split
    · rfl
    · have : r - σ.compacted - 1 < σ.changes.length := by unfold KVState.rev at hr; omega
      rw [List.getElem?_append_left this]

/-- A put's lease is set and not live (unit T3: `ErrLeaseNotFound`, the request rejected). -/
def KVState.leaseMissing (σ : KVState) (l : w64) : Prop := l ≠ W64 0 ∧ l ∉ σ.leases.ids

instance (σ : KVState) (l : w64) : Decidable (σ.leaseMissing l) := by
  unfold KVState.leaseMissing; infer_instance

theorem KVState.leaseMissing_zero (σ : KVState) : ¬ σ.leaseMissing (W64 0) := by
  simp [KVState.leaseMissing]

open Classical in
/-- **The operation's effect on the state**: a put not finding the previous key-value its
ignore flag needs changes nothing, else commits its one change; a range changes nothing; a
delete commits its range's deletions; a transaction whose path does not find a previous
key-value it needs changes nothing (`checkTxn`'s error), else commits the server's run
(`srvRunTxn`, nested branches by their verdicts at the state). (Unit T3) A put or transaction
naming a lease not in the table changes nothing (`ErrLeaseNotFound`); a grant that succeeds
(`leaseGrantOk`) adds its lease to the table; a revocation of a live lease deletes its keys at one
revision and removes it. -/
def kvOpStep : KVOp → KVState → KVState
  | .put o, σ =>
    if σ.leaseMissing o.leaseID then σ
    else if txn.needsPrev o && (mvcc.findKey o.key σ.kvs).isNone then σ
    else σ.commit [txn.putChangeOf o (mvcc.findKey o.key σ.kvs)]
  | .range _, σ => σ
  | .deleteRange o, σ => σ.commit (txn.delChanges σ.kvs o)
  | .txn t, σ =>
    if txn.PathsIgnOk σ.kvs (t.branch (txn.txnOk σ.kvs t)) ∧
        txn.PathsLeaseOk σ.kvs σ.leases.ids (t.branch (txn.txnOk σ.kvs t)) then
      σ.commit (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.1
    else σ
  | .leaseGrant id ttl, σ =>
    if leaseGrantOk σ.leases id ttl then { σ with leases := σ.leases ++ [(id, ttl)] } else σ
  | .leaseRevoke id, σ =>
    if id ∈ σ.leases.ids then
      { σ.commit (revokeChanges σ.kvs id) with leases := σ.leases.filter (fun p => p.1 ≠ id) }
    else σ

/-- **A request's effect on the state**: its operation's, or none. -/
def kvReqStep (rq : apply.IRRModel) (σ : KVState) : KVState :=
  match reqKVOp rq with
  | some op => kvOpStep op σ
  | none => σ

/-- **The results of the transaction `t` at the state `σ`** (2026-12-24): a read-only `t`'s gets each read the store
at the revision it names (`readRev`: the current one if none), its verdict and so its branch the current store's; a
writing `t`'s are the server's run's (`srvRunTxn`). Those of the run wherever no get names a revision
(`txnRunRes_latest`). -/
def txnRunRes (σ : KVState) (t : TxnModel) : List TxnOpResult :=
  txn.runRes (fun rev => (σ.at (σ.readRev rev)).kvs) (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t

theorem txnRunRes_latest (σ : KVState) (t : TxnModel)
    (h : txn.txnReadonly t = true → txn.getsRevLe 0 (t.branch (txn.txnOk σ.kvs t))) :
    txnRunRes σ t = (txn.srvRunTxn (W64 ((σ.rev + 1 : Nat) : Int)) σ.kvs t).2.2 :=
  txn.runRes_latest _ _ _ t
    (fun rev hr => by unfold KVState.readRev; rw [if_pos hr]; rfl) h

/-- A log's state answers a transaction as the log does (its gets at revisions the log has). -/
theorem txnRunRes_kvStateOf (l : mvcc.Log) (lt : LeaseTable) (t : TxnModel) (hl : l ≠ [])
    (h : txn.txnReadonly t = true →
      txn.getsRevLe ((l.length : Int) - 1) (t.branch (txn.txnOk (mvcc.stateAfter l) t))) :
    txnRunRes (kvStateOf l lt) t = txn.logRes l t := by
  have hpos := List.length_pos_iff.2 hl
  unfold txnRunRes txn.logRes
  rw [kvStateOf_kvs, kvStateOf_rev, show l.length - 1 + 1 = l.length by omega]
  cases hro : txn.txnReadonly t with
  | false => unfold txn.runRes; rw [hro]; rfl
  | true =>
  apply txn.runRes_congr
  intro o ho
  have hle := h hro o ho
  unfold KVState.readRev txn.logRead
  split
  · exact kvStateOf_kvs l
  · apply kvStateOf_at_kvs
    unfold sint.nat; unfold sint.Z at hle; omega

theorem kvStateOf_commitLog (l : mvcc.Log) {lt : LeaseTable} (cs : List mvcc.Change) (hl : l ≠ []) :
    kvStateOf (mvcc.commitLog l cs) lt = (kvStateOf l lt).commit cs := by
  have hpos := List.length_pos_iff.2 hl
  unfold mvcc.commitLog
  by_cases hc : cs = []
  · simp [hc, KVState.commit_nil]
  rw [if_neg hc]
  unfold KVState.commit kvStateOf
  rw [if_neg hc, mvcc.stateAt_append_lt _ _ hpos, List.drop_append_of_le_length (by omega)]

/-- A commit keeps the table. -/
theorem KVState.commit_leases (σ : KVState) (cs : List mvcc.Change) :
    (σ.commit cs).leases = σ.leases := by
  unfold KVState.commit; split <;> rfl

/-- **The backend's log follows the state**: the state after a request's backend log, at the
backend's table after it, is the request's step on the state before (a log with a revision: the
server's always has two); (unit T3, L3a) at any table, for any request. -/
theorem kvStateOf_backendLog (lt : LeaseTable) (rq : apply.IRRModel) (l : mvcc.Log) (hl : l ≠ []) :
    kvStateOf (backendLog lt rq l) (backendTable rq lt) = kvReqStep rq (kvStateOf l lt) := by
  have hpos := List.length_pos_iff.2 hl
  have hrev : (kvStateOf l lt).rev + 1 = l.length := by rw [kvStateOf_rev]; omega
  have hs : (kvStateOf l lt).kvs = mvcc.stateAfter l := kvStateOf_kvs l
  have hT : apply.dispatchKind rq ≠ .leaseGrant → apply.dispatchKind rq ≠ .leaseRevoke →
      backendTable rq lt = lt := by
    intro h1 h2; unfold backendTable; split <;> first | rfl | contradiction
  unfold backendLog kvReqStep reqKVOp
  cases hk : apply.dispatchKind rq
  case put =>
    rw [hT (by rw [hk]; decide) (by rw [hk]; decide)]
    dsimp only
    cases hp : rq.put with
    | none => rfl
    | some op =>
      simp only [Option.map_some, kvOpStep]
      by_cases hm : leaseMissingIn lt op.leaseID
      · rw [if_pos hm, if_pos (show (kvStateOf l lt).leaseMissing op.leaseID from hm)]
      rw [if_neg hm, if_neg (show ¬ (kvStateOf l lt).leaseMissing op.leaseID from hm), hs]
      split
      · rfl
      · have : l ++ [[txn.putChangeOf op (mvcc.findKey op.key (mvcc.stateAfter l))]] =
            mvcc.commitLog l [txn.putChangeOf op (mvcc.findKey op.key (mvcc.stateAfter l))] := by
          simp [mvcc.commitLog]
        rw [this, kvStateOf_commitLog _ _ hl]
  case range =>
    rw [hT (by rw [hk]; decide) (by rw [hk]; decide)]
    dsimp only
    cases hp : rq.range with
    | none => rfl
    | some o => rfl
  case deleteRange =>
    rw [hT (by rw [hk]; decide) (by rw [hk]; decide)]
    dsimp only
    cases hp : rq.deleteRange with
    | none => rfl
    | some op =>
      simp only [Option.map_some, kvOpStep]
      rw [kvStateOf_commitLog _ _ hl, hs]
  case txn =>
    rw [hT (by rw [hk]; decide) (by rw [hk]; decide)]
    dsimp only
    cases hp : rq.txn with
    | none => rfl
    | some t =>
      simp only [Option.map_some, kvOpStep]
      rw [hs, hrev, show (kvStateOf l lt).leases = lt from rfl]
      by_cases hi : txn.PathsIgnOk (mvcc.stateAfter l) (t.branch (txn.txnOk (mvcc.stateAfter l) t)) ∧
          txn.PathsLeaseOk (mvcc.stateAfter l) lt.ids (t.branch (txn.txnOk (mvcc.stateAfter l) t))
      · rw [if_pos hi, if_pos hi, kvStateOf_commitLog _ _ hl]
      · rw [if_neg hi, if_neg hi]
  case leaseGrant =>
    dsimp only
    unfold backendTable
    rw [hk]
    dsimp only
    cases hp : rq.leaseGrant with
    | none => rfl
    | some g =>
      simp only [Option.map_some, kvOpStep]
      by_cases hg : leaseGrantOk lt g.id g.ttl
      · rw [if_pos hg, if_pos (show leaseGrantOk (kvStateOf l lt).leases g.id g.ttl from hg)]; rfl
      · rw [if_neg hg, if_neg (show ¬ leaseGrantOk (kvStateOf l lt).leases g.id g.ttl from hg)]
  case leaseRevoke =>
    dsimp only
    unfold backendTable
    rw [hk]
    dsimp only
    cases hp : rq.leaseRevoke with
    | none => rfl
    | some id =>
      simp only [Option.map_some, kvOpStep]
      by_cases hi : id ∈ lt.ids
      · rw [if_pos hi, if_pos hi, if_pos (show id ∈ (kvStateOf l lt).leases.ids from hi),
          kvStateOf_commitLog _ _ hl, hs]
        unfold KVState.commit
        split <;> rfl
      · rw [if_neg hi, if_neg hi, if_neg (show id ∉ (kvStateOf l lt).leases.ids from hi)]
  all_goals rw [hT (by rw [hk]; decide) (by rw [hk]; decide)]; try rfl

/-! ## The compaction revision of a raft log (moved from M2's apply Draft at #7-cmp's Freeze) -/

section crev
variable [GooseExts]

/-- **An entry's effect on the compaction revision**, from the consistent index `c₀` with the
chain `ch` (`kvEntry`'s twin): a normal entry with data that decodes is dispatched (`v3` iff above
`c₀`): `apply.dispatchCrev`. -/
def kvCrevEntry (c₀ : w64) (ch : apply.Chain) (crev : Int) (m : EntryModel) : Int :=
  if m.typ = W32 0 then
    if m.data = [] then crev
    else match apply.irrDecode m.data with
      | some rq => apply.dispatchCrev ch rq (decide (uint.Z c₀ < uint.Z m.index)) crev
      | none => crev
  else crev

/-- The compaction revision after the raft log `A`, from `crev₀`. -/
def kvCrevOf (c₀ : w64) (ch : apply.Chain) (crev₀ : Int) (A : List EntryModel) : Int :=
  A.foldl (kvCrevEntry c₀ ch) crev₀

theorem kvCrevEntry_ge (c₀ : w64) (ch : apply.Chain) (crev : Int) (m : EntryModel) :
    crev ≤ kvCrevEntry c₀ ch crev m := by
  unfold kvCrevEntry
  split
  · split
    · exact Int.le_refl _
    · split
      · exact apply.dispatchCrev_ge _ _ _ _
      · exact Int.le_refl _
  · exact Int.le_refl _

theorem kvCrevOf_ge (c₀ : w64) (ch : apply.Chain) (A : List EntryModel) :
    ∀ crev₀ : Int, crev₀ ≤ kvCrevOf c₀ ch crev₀ A := by
  induction A with
  | nil => intro crev₀; exact Int.le_refl _
  | cons m A ih =>
    intro crev₀
    exact Int.le_trans (kvCrevEntry_ge c₀ ch crev₀ m) (ih (kvCrevEntry c₀ ch crev₀ m))

/-- A plain entry leaves the compaction revision as it is. -/
theorem kvCrevEntry_plain (c₀ : w64) (ch : apply.Chain) (crev : Int) (m : EntryModel)
    (h : plainEntry m) : kvCrevEntry c₀ ch crev m = crev := by
  unfold kvCrevEntry
  split
  · split
    · rfl
    · rename_i ht hd
      split
      · rename_i rq hrq
        exact apply.dispatchCrev_nonCmp _ _ _ _ (plainReq_nonCmp rq (h ht hd rq hrq))
      · rfl
  · rfl

/-- An admitted entry leaves the compaction revision at `-1` or at least `1` (a compaction in M2's
scope is at a revision `≥ 1`). -/
theorem kvCrevEntry_pos (c₀ : w64) (ch : apply.Chain) (crev : Int) (m : EntryModel)
    (hm : plainEntryM .none m) (hc : crev = -1 ∨ 1 ≤ crev) :
    kvCrevEntry c₀ ch crev m = -1 ∨ 1 ≤ kvCrevEntry c₀ ch crev m := by
  unfold kvCrevEntry
  split
  · split
    · exact hc
    · rename_i ht hd
      split
      · rename_i rq hrq
        rcases plainEntryM_lg_false m hm ht hd rq hrq with hp | ⟨⟨-, r, hr, h1⟩, -, -⟩ | hp | hp
        rotate_right
        · rw [apply.dispatchCrev_nonCmp _ _ _ _ (alarmPropOk_nonCmp rq hp)]; exact hc
        rotate_right
        · rw [apply.dispatchCrev_nonCmp _ _ _ _ (primaryPropOk_nonCmp rq hp)]; exact hc
        · rw [apply.dispatchCrev_nonCmp _ _ _ _ (plainReq_nonCmp rq hp)]; exact hc
        · unfold apply.dispatchCrev
          split
          · rw [hr]
            simp only
            unfold apply.cmpRevAfter
            split
            · right; exact h1
            · exact hc
          · exact hc
      · exact hc
  · exact hc

/-- **An entry leaves the compaction revision or raises it to a compaction's revision.** -/
theorem kvCrevEntry_cases (c₀ : w64) (ch : apply.Chain) (crev : Int) (m : EntryModel) :
    kvCrevEntry c₀ ch crev m = crev ∨ ∃ (rq : apply.IRRModel) (r : w64), m.typ = W32 0 ∧
      m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.dispatchKind rq = .compaction ∧
      rq.compaction = some r ∧ kvCrevEntry c₀ ch crev m = sint.Z r := by
  unfold kvCrevEntry
  by_cases ht : m.typ = W32 0
  · rw [if_pos ht]
    by_cases hd : m.data = []
    · rw [if_pos hd]; left; rfl
    · rw [if_neg hd]
      cases hdec : apply.irrDecode m.data with
      | none => left; rfl
      | some rq =>
        simp only
        unfold apply.dispatchCrev
        split
        · rename_i hc
          cases hrc : rq.compaction with
          | none => left; rfl
          | some r =>
            simp only
            unfold apply.cmpRevAfter
            by_cases hlt : crev < sint.Z r
            · rw [if_pos hlt]; right; exact ⟨rq, r, ht, hd, rfl, hc.2.1, hrc, rfl⟩
            · rw [if_neg hlt]; left; rfl
        · left; rfl
  · rw [if_neg ht]; left; rfl

end crev

/-! ### No table holds the id `0` (the lease-expiry plan's X7: a revocation's KV identity) -/

section ne0

theorem backendTable_ne0 (rq : apply.IRRModel) (lt : LeaseTable) (h : W64 0 ∉ lt.ids) :
    W64 0 ∉ (backendTable rq lt).ids := by
  unfold backendTable
  split
  · split
    · split
      · rename_i hok
        simp only [LeaseTable.ids, List.map_append, List.mem_append, List.map_cons, List.map_nil,
          List.mem_singleton, not_or]
        exact ⟨h, fun e => hok.1 e.symm⟩
      · exact h
    · exact h
  · split
    · split
      · intro hm; apply h
        unfold LeaseTable.ids at hm ⊢
        obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
        exact List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, he⟩
      · exact h
    · exact h
  · exact h

theorem chainTable_ne0 (rq : apply.IRRModel) (lt : LeaseTable) (h : W64 0 ∉ lt.ids) :
    ∀ c : apply.Chain, W64 0 ∉ (chainTable c rq lt).ids
  | .backend => backendTable_ne0 rq lt h
  | .corrupt c => by
    simp only [chainTable]; split
    · exact h
    · exact chainTable_ne0 rq lt h c
  | .capped c => by
    simp only [chainTable]; split
    · exact h
    · exact chainTable_ne0 rq lt h c
  | .auth _ c => by simp only [chainTable]; exact chainTable_ne0 rq lt h c
  | .quota c => by simp only [chainTable]; exact chainTable_ne0 rq lt h c

theorem kvTable_ne0 (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (m : EntryModel)
    (h : W64 0 ∉ lt.ids) : W64 0 ∉ (kvTable c₀ ch lt m).ids := by
  unfold kvTable dispatchTable
  split
  · split
    · exact h
    · split
      · split
        · exact h
        · exact chainTable_ne0 _ lt h ch
      · exact h
  · exact h

/-- **No table of the model holds `0`** (a grant needs `id ≠ 0`, `leaseGrantOk`). -/
theorem kvTableOf_ne0 (c₀ : w64) (ch : apply.Chain) :
    ∀ (lt : LeaseTable) (A : List EntryModel), W64 0 ∉ lt.ids → W64 0 ∉ (kvTableOf c₀ ch lt A).ids
  | lt, [], h => h
  | lt, m :: A, h => kvTableOf_ne0 c₀ ch (kvTable c₀ ch lt m) A (kvTable_ne0 c₀ ch lt m h)

end ne0

end EtcdGrove
end Perennial
