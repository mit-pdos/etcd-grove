-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/RaftBootFix.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart).

## Raft's boot law (keepfix (c) law 3, 2026-12-10)

The ghost step etcd's restart takes at `bootstrap`'s catch-up (fork `catchUpWithBackend`,
`94728676f`, bootstrap.go:759-819): with no node of the id running, its durable state moves to the
hard state and log the catch-up writes. Texts approved by coordinator-E (#84 7582078361, approved
7582099257); they replace the unlanded `etcd-safe-bootlaw/2026-11-27` text (fork `828afc98f`'s
`Term_w+1`). The server side's bridge from its pair and raft-term certificate to these premises is
`srvCIPair_rtCert_bridge` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/CIPair.lean`).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvNode
public import KvRaft.Proof.go_etcd_io.raft.v3.InvNodeRule

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The durable state after the boot step's catch-up** (fork `94728676f`, bootstrap.go:759-819):
`T = max t rt` (the backend's consistent index's term `t`, the raft term saved with it `rt`); the term
raised to `T` when it is above the member's, with the vote cleared, and kept with the vote otherwise
(bootstrap.go:778-781). (A) The log holds `(ci, t)`: it is kept, the commit raised to `max S.commit ci`.
(B) Otherwise the log is replaced by the empty log at the base `(t, ci)` (the snapshot record at `ci`),
the commit `ci`. -/
def raftBootFix (S : RaftState) (ci : Nat) (t rt : w64) : RaftState :=
  let T := if uint.Z t ≤ uint.Z rt then rt else t
  let up := uint.Z S.term < uint.Z T
  let term := if up then T else S.term
  let vote := if up then W64 0 else S.vote
  if plogTermAt S.base S.ents (W64 ci) = some t then
    { S with term, vote, commit := if uint.nat S.commit < ci then W64 ci else S.commit }
  else
    { term, vote, base := entryID.mk t (W64 ci), ents := [], commit := W64 ci }

end pure

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [CrashGS GF]

/-- **Raft's boot law, running form** (the code, after catch-up's `Sync`): node `id` vacant and armed
(`nodeVacantA`), the generation running (`notCrashed`), its durable state `S` with base below the
backend's consistent index `ci` (the committed log `l`'s entry `e` at `ci`), its commit below `ci` when
the log does not hold `(ci, e.term)` (case (B)), raft having committed the log through `c ≥ ci` at the
saved raft term `rt ≠ 0` (`committedAtTerm`): the durable state moves to `raftBootFix S ci e.term rt`. -/
abbrev raftBootFix.law : Prop :=
  ∀ (γ : Cluster) (N : Namespace) (id : w64) (x : CrashNames) (S : RaftState) (l : List LogEntry)
    (ci : Nat) (e : LogEntry) (rt c : w64) (E : CoPset),
  ↑N ⊆ E → 0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → uint.Z S.base.index' < ci →
  (plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci) →
  ci ≤ uint.nat c → rt ≠ W64 0 →
  ⊢ notCrashed -∗ isCluster (GF := GF) γ N -∗ nodeVacantA γ id x -∗ isCommittedLogLb γ l -∗
    committedAtTerm γ N rt c -∗ raftState γ id S ={E}=∗
    notCrashed ∗ nodeVacantA γ id x ∗ raftState γ id (raftBootFix S ci e.term rt)

/-- **Raft's boot law, crash form** (a crash kept the moved state before catch-up's `Sync`, the
recovery's `I_comp_crash`): the same move over the unarmed vacancy (`nodeVacant`), with no
generation running. -/
abbrev raftBootFixC.law : Prop :=
  ∀ (γ : Cluster) (N : Namespace) (id : w64) (S : RaftState) (l : List LogEntry)
    (ci : Nat) (e : LogEntry) (rt c : w64) (E : CoPset),
  ↑N ⊆ E → 0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → uint.Z S.base.index' < ci →
  (plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci) →
  ci ≤ uint.nat c → rt ≠ W64 0 →
  ⊢ isCluster (GF := GF) γ N -∗ nodeVacant γ id -∗ isCommittedLogLb γ l -∗
    committedAtTerm γ N rt c -∗ raftState γ id S ={E}=∗
    nodeVacant γ id ∗ raftState γ id (raftBootFix S ci e.term rt)

end spec

end EtcdGrove
end Perennial
