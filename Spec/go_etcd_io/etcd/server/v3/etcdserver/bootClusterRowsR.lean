/-
**The cluster rows of `bootOkR` at a restart** (bootstrap restart S5, R1, 2026-12-03, the coordinator's decision,
option (a)): the restart's analogue of `bootClusterRows.spec`, a law that `bootstrap`'s `haveWAL` branch takes. Proved
since 2026-12-12 (`Proof/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRowsR.lean`; ledger "rowsR: …"), over the
premise `membership.memIdsOk mem` its callers have of the rest model's members (`restModelAt_memIdsOk`). Not a Go
function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The recovered cluster's `Members()` stays its recovered members, and its names-only apply rows hold**
(a law, not proved; `bootClusterRows.spec`'s restart analogue). Of the cluster `c` as `Finalize`'s restart arm
leaves it (its lock, `membership.isRaftCluster`; its id `cid`; the apply thread's half of its members `mem`, which
`cl.Recover` loaded from the backend's `members` bucket): `membersDirOk mem ps dir` (2026-12-11, ledger
"`bootClusterRows.spec` …": until then the persistent `srvMembersDir c ps dir`, false, and `c` not nil), at the
ids `ps`, `mem`'s keys in ascending order (`membership.idsSorted`, `MembersByID`'s sort
of the map's members), each with the directory's URLs (`dir`, the premise on `mem`'s records).
Why Go meets it: `Recover` fills `c.members` from the bucket and nothing after `bootstrap` adds or removes a
member of a static cluster (the plan's scope), so every later `Members()` copies those records, sorted by id; the
URLs are the ones the boot log's conf changes recorded, which Go parsed when it first booted the cluster.
(cluster-writers, 2026-12-08: until then also `clusterApplyRest c`, now proved, `clusterApplyRest_of`; as
`bootClusterRows.spec`.) (2026-12-12, ledger "rowsR: …") Each recovered member is under its own id
(`membership.memIdsOk mem`, the developer invariant I-M): `readMembersFromBackend` keys the map by `m.ID`, and the rest
model inserts each member at its own id; until then not a premise, and the law unprovable. (Until 2026-12-11 also the
opaque `membership.peerURLsOk`, deleted: ledger "`membership.peerURLsOk` …".) -/
abbrev bootClusterRowsR.spec : Prop :=
  ∀ (c : Loc) (cid : w64) (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString),
  membership.idsSorted mem ps → membership.memIdsOk mem →
  (∀ f ∈ ps, (mem.lookup f).map apply.MemberM.peerURLs = some (dir f)) →
  membership.isRaftCluster (GF := GF) c ∗ membership.clusterCid c cid ∗ membership.clusterMem c mem ⊢
  membership.clusterMem c mem ∗ ⌜membersDirOk mem ps dir⌝

end spec

end EtcdGrove
end Perennial
