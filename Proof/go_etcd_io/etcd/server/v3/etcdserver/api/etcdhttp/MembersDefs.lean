/-
**The peer members handler's cluster** (#85, 2026-12-04, the #85 lead's 7423335941):
`peerMembersHandler.ServeHTTP.spec` is parametric in the cluster contract `clusterOk`; its proof is at
etcd's, `rcClusterOk` (`h.cluster` a `*membership.RaftCluster`, `api.Cluster`'s dynamic type in etcd),
what `RaftCluster.ID` and `RaftCluster.Members` take. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.PeerMuxDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **etcd's cluster behind the peer members handler** (persistent): `c` is the `*membership.RaftCluster`
`l`, its lock invariant at some side condition (`isRaftClusterG`, what `Members()` takes) and its id
`cid` (`clusterCid`, what `ID()` takes). -/
def etcdhttp.rcClusterOk (c : GoInterface) : IProp GF :=
  iprop(∃ (l : Loc) (RM : membership.RcSide GF) (cid : w64),
    ⌜c = interface.mkOk
      (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #l⌝ ∗
    membership.isRaftClusterG l RM ∗ membership.clusterCid l cid)

instance etcdhttp.rcClusterOk_persistent (c : GoInterface) :
    Persistent (etcdhttp.rcClusterOk (GF := GF) c) := by
  unfold etcdhttp.rcClusterOk; infer_instance

end defs

end EtcdGrove
end Perennial
