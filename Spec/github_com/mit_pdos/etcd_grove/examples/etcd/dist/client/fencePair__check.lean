/- Both calls consume one turn. Only the second needs the transaction. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.FencePair
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.ClientCallDistLaws
public import Proof.go_etcd_io.etcd.client.v3.concurrency.FenceBuilder

@[expose] public section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1500000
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

abbrev fencePair.check.spec : Prop :=
  ∀ [_π : NetProtoGS] (cl api pair : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (γ : KMNames) (P : GoString → Prop) (pfx : GoString)
    (names : Bool → GName) (ids : Bool → w64) (side : Bool)
    (cmp : go_etcd_io.etcd.client.v3.Cmp) (key : GoString) (rev R : w64) (resp : Loc) (fresh : Bool),
  γ.W = onePutLog P → (∀ k, pfx <+: k → P k) → pfx.length + 17 ≤ 2 ^ 28 → ids false ≠ ids true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ kvClientAt cl api eps V Γ ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
     isKv api γ.kv false ∗ kmInv γ ∗
     isFencePair (EM := etcdModelOfKV γ) names ids pfx pair ∗ fenceTurn names side ∗
     cmpAt cmp (createGuard key rev) ∗ fenceAt (EM := etcdModelOfKV γ) pfx rev R ∗
     acquisition (EM := etcdModelOfKV γ) pfx key (ids side) rev resp fresh }}
    (App (App (App (App (Val (pair @!! go.GoType.PointerType client.fencePair.ty @!! go!"check"))
      (Val #(GoInterface.ok ci))) (Val #cl)) (Val #key)) (Val #cmp))
  {{ (ok : Bool), RET #ok; levelTok 0 }}

end Perennial.EtcdGrove.etcd_dist_client
