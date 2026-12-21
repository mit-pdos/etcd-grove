/- One contender checks its mutex acquisition and then its election result. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.fencePair__check
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ContenderClient

@[expose] public section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net concurrency etcd_dist
open EtcdGrove.client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [cn : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

abbrev lockPrefix : GoString := go!"locks/mutex" ++ go!"/"
abbrev electionPrefix : GoString := go!"locks/election" ++ go!"/"

abbrev contend.spec : Prop :=
  ∀ [_π : NetProtoGS] (cl api s locks leaders : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (γ : KMNames) (σ : SessionNames) (P : GoString → Prop)
    (mn en : Bool → GName) (ids : Bool → w64) (side : Bool) (value : GoString),
  γ.W = onePutLog P → (∀ k, lockPrefix <+: k → P k) → (∀ k, electionPrefix <+: k → P k) →
  ids false ≠ ids true → value.length ≤ concStrMax →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ kvClientAt cl api eps V Γ ∗ context.isContext ci cd ∗
     metadata.outgoingCtxOkC ci ∗ context.isCancelCtxCtx ci cd ∗ ctxErrClient ci cd ∗
     isKv api γ.kv false ∗ kmInv γ ∗
     isSession (EM := etcdModelOfKV γ) s σ cl (ids side) ∗
     locksClient γ cl lockPrefix ∗
     locksClient γ cl electionPrefix ∗
     isFencePair (EM := etcdModelOfKV γ) mn ids lockPrefix locks ∗ fenceTurn mn side ∗
     isFencePair (EM := etcdModelOfKV γ) en ids electionPrefix leaders ∗ fenceTurn en side }}
    (App (App (App (App (App (Val (@! client.contend)) (Val #(GoInterface.ok ci)))
      (Val #s)) (Val #locks)) (Val #leaders)) (Val #value))
  {{ (ok : Bool), RET #ok; levelTok 0 }}

end Perennial.EtcdGrove.etcd_dist_client
