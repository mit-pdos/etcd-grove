/-
Report whether the test observed expiry after the snapshot check.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.LeaseDefs
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.view

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [esrv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The minimum-TTL grant may fail. Only a successful grant supplies an id and a lower bound. -/
def probeResult (γl : GName) (probe : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (id : w64) (i : Nat),
    structFieldRef go_etcd_io.etcd.client.v3.LeaseGrantResponse go!"ID" probe ↦□ id ∗
    lease.lessorLb γl i) ∨ ⌜err ≠ GoInterface.nil⌝)

instance probeResult_persistent (γl : GName) (probe : Loc) (err : GoInterface) :
    Persistent (probeResult (GF := GF) γl probe err) := by
  unfold probeResult
  infer_instance

abbrev catchupResult.spec : Prop :=
  ∀ [π : NetProtoGS] (cl : Loc) (ep : GoString) (V : WEnv GF) (Γ : DistView) (mid : w64)
    (probe : Loc) (err : GoInterface),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  -- (#84 part 2, group L, 2026-12-04) an auth-off view (the lease calls' theorems need it)
  Γ.auth = false →
  Γ.kv.lm = .revocable →
  -- (F2 axiom review, 2026-11-26) the members' lessor names distinct (the lessor axioms' premise)
  (∀ a b : w64, Γ.ls a = Γ.ls b → a = b) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ memberCli cl ep V Γ mid ∗ probeResult (Γ.ls mid) probe err }}
    (App (App (App (Val (@! client.catchupResult)) (Val #cl)) (Val #probe)) (Val #err))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
