/-
A fresh grant on the first member after the final member observed a revocation.
The registration must connect its reply to subsequent listings on that same member.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.GrantHistory

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Defs
public import Proof.go_etcd_io.etcd.client.v3.TimeoutCtx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_leasecatchup

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.Assumptions]

/-- The revocable registration also accepts a log prefix and orders its reply after that prefix. -/
def catchupGrant (E : apply.AEnv GF) (ρ : ReqNames) :
    GrpcSpec (GF := GF) pbLeaseGrantRequest pbLeaseGrantResponse :=
  fun req Φ => iprop(leaseRightPre ρ.kv
    (etcdLeaseGrantSpecLive (EM := v3rpc.etcdModelOfServer E ρ.rd false) (mvcc.api.mvccLeases E.γ))
    req Φ ∨ etcd_dist.leaseGrantBarrierV (mvcc.api.mvccLeases E.γ) ρ.kv req Φ)

abbrev bridgeGrantLaw : Prop :=
  ∀ (γn : NetNames GF) (s : Loc) (id : w64) (ρ : ReqNames) (E : apply.AEnv GF)
    (cid mid : w64) (R : v3rpc.WSrv GF) (b c : GoString) (γ : SrvRaft),
    cluster3.memberAt γn s id ρ E cid mid R b c γ .revocable ⊢
      isGrpcRpc b go!"/etcdserverpb.Lease/LeaseGrant" (catchupGrant E ρ)

abbrev catchupMissing.spec : Prop :=
  ∀ (cl : Loc) (V : client.WEnv GF) (ρ : ReqNames) (E : apply.AEnv GF) (id : w64) (P : List EntryModel),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  id ∈ srvGrantLog P → id ∉ (kvLeases ρ.kv P).ids →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup ∗
      levelTok 0 ∗ isNewClient cl [clusterCfg.Bridge1'] V ∗
      isGrpcRpc clusterCfg.Bridge1' go!"/etcdserverpb.Lease/LeaseGrant" (catchupGrant E ρ) ∗
      isGrpcRpc clusterCfg.Bridge1' go!"/etcdserverpb.Lease/LeaseLeases"
        (etcdLeaseLeasesSpecLive (mvcc.api.mvccLeases E.γ)) ∗
      kvLeaseRight ρ.kv ∗ monoListLbOwn ρ.kv.rlog P }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.leasecatchup.catchupMissing))
      (Val #cl)) (Val #id))
  {{ (b : Bool), RET #b; levelTok 0 }}

end spec

end etcd_leasecatchup
end EtcdGrove
end Perennial
