/-
**What the machines of a deployment with a discovery service hold of the service** (discovery, 2026-12-28): `discStart d`, given by the
service's start (`TwoClusterLinked.lean`), and `discAt d`, the form every deployment has. Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DiscoveryKV
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What the discovery service's start gives the machines that use it** (persistent): its members' addresses serve etcd at a view `Γ`
with no auth, whose KV is written only from what the deployment writes there (`disc.table`). -/
def discStart [π : NetProtoGS] (d : Deployment) : IProp GF :=
  iprop(∃ Γ : DistView, ⌜Γ.auth = false⌝ ∗ membersAt (Gg := G) (d.discovery.map Member.client) Γ ∗
    disc.kvTable (GF := GF) Γ.kv (disc.table d))

instance discStart_persistent [π : NetProtoGS] (d : Deployment) :
    Persistent (discStart (GF := GF) d) := by unfold discStart; infer_instance

/-- **A deployment has no discovery service, or its service has started** (persistent). -/
def discAt [π : NetProtoGS] (d : Deployment) : IProp GF :=
  iprop(⌜d.discovery = []⌝ ∨ discStart d)

instance discAt_persistent [π : NetProtoGS] (d : Deployment) :
    Persistent (discAt (GF := GF) d) := by unfold discAt; infer_instance

theorem discAt_none [π : NetProtoGS] {d : Deployment} (h : d.discovery = []) :
    ⊢ discAt (GF := GF) d := by
  iunfold discAt
  ileft
  ipureintro
  exact h

theorem discAt_start [π : NetProtoGS] (d : Deployment) : discStart (GF := GF) d ⊢ discAt d := by
  iintro H
  iunfold discAt
  iright
  iexact H

end etcd_dist
end EtcdGrove
end Perennial

end
