/- Lean-first (no Rocq counterpart).

# The lazy tie's ahead disjunct (S0, findings 1 and 8; coordinator-E #84 7581368028, batch text 7587415329, approved
7587429808)

`compArmII`'s per-prefix tie (`CompLaws.lean`) is `wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0`: a prefix a crash may
keep reads either a state raft's `S` holds, or, after catch-up's `SaveSnapshot` and `Save` (`catchUpWithBackend`, etcd
fork `94728676f`, `bootstrap.go:759-819`), the state raft's boot law (law 3, `raftBootFixC.law`) moves `S` to. The
witnesses of `bootFixOf` are exactly `raftBootFixC.law`'s premises, so a crash applies the law (`bootFixOf_crash`).
The prefixes' reads are `storage/WalCatchupPrefix.lean`'s.

Defs tier: definitions and lemmas over the law as a hypothesis (no `wp_proof`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Spec.go_etcd_io.raft.v3.RaftBootFix

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A prefix read ahead of raft's state `S`** (S0 lazy tie, coordinator-E #84 7587415329): the records `σ0` are the
WAL's crash image of `raftBootFix S ci e.term rt`, the state catch-up writes (`catchUpWithBackend`, etcd fork
`94728676f`, `bootstrap.go:759-819`: the backend's consistent index `ci`, its entry `e` in the committed log `l`, the
raft term `rt` saved with it, committed through `c ≥ ci`), with `raftBootFixC.law`'s premises. -/
def bootFixOf (cl : Cluster) (S : RaftState) (σ0 : StorContents) : IProp GF :=
  iprop(∃ (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64),
    ⌜0 < ci ∧ ci < 2 ^ 64 ∧ l[ci - 1]? = some e ∧ uint.Z S.base.index' < ci ∧
      (plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci) ∧ ci ≤ uint.nat c ∧ rt ≠ W64 0⌝ ∗
    isCommittedLogLb cl l ∗ committedAtTerm cl srvClusterN rt c ∗
    wal.crashImageR cl (raftBootFix S ci e.term rt) σ0)

instance bootFixOf_persistent (cl : Cluster) (S : RaftState) (σ0 : StorContents) :
    Persistent (bootFixOf (GF := GF) cl S σ0) := by
  unfold bootFixOf wal.crashImageR; infer_instance

end defs

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [CrashGS GF]

/-- **The lazy tie at a crash** (S0, coordinator-E #84 7587415329): over raft's boot law in its crash form
(`raftBootFixC.law`), a tie read ahead of `S` (`bootFixOf`) moves raft's durable state to the one the prefix holds;
a tie at `S` keeps it. -/
theorem bootFixOf_crash (hBF : raftBootFixC.law (GF := GF)) (cl : Cluster) (id : w64) (S : RaftState)
    (σ0 : StorContents) (E : CoPset) (hE : ↑srvClusterN ⊆ E) :
    ⊢ isCluster (GF := GF) cl srvClusterN -∗ nodeVacant cl id -∗ raftState cl id S -∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) ={E}=∗
      nodeVacant cl id ∗ ∃ S', raftState cl id S' ∗ wal.crashImageR cl S' σ0 := by
  iintro #Hcl Hv HS Ht
  icases Ht with (Hci | Hbf)
  · imodintro
    isplitl [Hv]
    · iexact Hv
    · iexists S
      isplitl [HS]
      · iexact HS
      · iexact Hci
  · unfold bootFixOf
    icases Hbf with ⟨%l, %ci, %e, %rt, %c, %hp, #Hl, #Hct, Hci⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
    ihave Hm := hBF cl srvClusterN id S l ci e rt c E hE h0 h1 h2 h3 h4 h5 h6 $$ Hcl Hv Hl Hct HS
    imod Hm with ⟨Hv, HS⟩
    imodintro
    isplitl [Hv]
    · iexact Hv
    · iexists raftBootFix S ci e.term rt
      isplitl [HS]
      · iexact HS
      · iexact Hci

end crash

end Robust
end etcd_dist
end EtcdGrove
end Perennial
