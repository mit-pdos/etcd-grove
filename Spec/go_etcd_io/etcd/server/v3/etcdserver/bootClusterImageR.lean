/-
**The restart's image tie for the cluster `bootstrap` has just built** (bootstrap restart S5, G12, 2026-12-03, the
coordinator's decision, option (a); `notes/bootstrap-restart-s5.md`, Packet "G12"): a law that `bootstrap`'s `haveWAL`
branch takes for `Finalize`'s restart arm, specified here and not proved, a hypothesis of the results that reach it
(`?` in the server's link). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh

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

/-- **The image's membership buckets are good for the restart's freshly built cluster** (a law, not proved; the
restart's version of the image tie). Of the cluster `c` as `bootstrapCluster`'s restart arm builds it
(`clusterBuiltR c cfg id cid`: its local id `id`, the WAL metadata's, no members yet), and a backend image `D` of the
committed log `L` (`imageRestAt γk boot i L D`, at `γk.c0 = 0`) whose members are the static cluster's (the members of
the rest model `restModel 0 boot L` are the boot log's, with their peer URLs), `id` one of the boot log's ids `ps`
(`srvBootLogOk ps boot`) and the log's cluster requests accepted (`clusterVerLogOk L`): the tracked membership buckets
of `D` (`rbData P D`, `P` tracking the three membership buckets, with the buckets `Finalize` creates,
`schema.withMemBkts`) hold an image (`membership.clusterImageOk`; B1, 2026-12-04: `memBucketsOk` defined, until then an opaque of `c`)
of the rest model's members. What `Finalize`'s restart arm takes (`bootstrappedCluster.Finalize.spec`, `haveWAL`).

Why Go meets it (as `membership.clusterImageOk_restModel`'s argument, at the restart's freshly built cluster): the
buckets are the rest model's (`imageRestAt`'s `bkRestAtNAL … ∧ authBucketsAt srvAuthSt0` on the membership buckets), which decode to the rest
model's members (each written under its own id by the apply thread, none removed in a static cluster), the local
member `id` is among them (the boot log's ids, `id ∈ ps`), and the version the log's cluster requests leave is one
`MustDetectDowngrade` accepts (`clusterVerLogOk`); none of this depends on `c` beyond its local id, which
`bootstrapCluster` set from the WAL's metadata. Why it is open: `memBucketsOk` is an opaque of `c` (its local member),
so a fact of it at a new cluster is produced only by an axiom about that cluster; the one there is,
`clusterImageOk_restModel`, needs the cluster's lock invariant, its members and raft's log ghost state, which a
cluster before `Recover` has not. Discharged once `memBucketsOk` is defined over the buckets
(`notes/recover-proof.md`'s R-B1/B6/B7 route, branch `recover-proof/2026-12-03`): then the fact is a pure lemma of
the image.

(G12b, bootstrap restart S6, 2026-12-03, approved by coordinator-E on #50, 17:25; found by etcd-grove-03, #50
7386432768; `notes/axiom-review/g12b-clusterimage-bootlen.md`) It takes the bootstrap log applied (`boot.length ≤
uint.nat i`). Without it the law was false of Go at `i < boot.length`: the image's membership buckets then hold only the
conf changes of the log's first `i` entries (none at `i = 0`, a crash after raft's first `Save` and before the backend's
first commit), not every boot member, while the conclusion claims `clusterImageOk` of all of them. Harmless until now
only because `memBucketsOk` is opaque. Both callers have it: the crash contract's first case from AR-11's `bootLen ≤ i`,
its second case from `bootLen ≤ σ.b` (G12b), each through G12c's `γ.cl.bootLen = γ.boot.length`. -/
abbrev bootClusterImageR.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64) (γk : KVNames)
    (boot : List EntryM) (i : w64) (L : List EntryModel) (D : backend.Data) (P : backend.BParams)
    (ps : List w64),
  γk.c0 = W64 0 → imageRestAt γk boot i L D →
  -- (G12b, S6, 2026-12-03, approved, coordinator-E #50 17:25) the bootstrap log applied (see the docstring)
  boot.length ≤ uint.nat i →
  (∀ f, ((restModel (W64 0) boot L).mem.lookup f).map apply.MemberM.peerURLs =
    ((memBoot boot).lookup f).map apply.MemberM.peerURLs) →
  srvBootLogOk ps boot → id ∈ ps → clusterVerLogOk L →
  P.has mvcc.membersBI → P.has mvcc.membersRemovedBI → P.has mvcc.clusterBI →
  clusterBuiltR (GF := GF) c cfg id cid ⊢
    clusterBuiltR c cfg id cid ∗
    ⌜membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) (restModel (W64 0) boot L).mem⌝

end spec

end EtcdGrove
end Perennial
