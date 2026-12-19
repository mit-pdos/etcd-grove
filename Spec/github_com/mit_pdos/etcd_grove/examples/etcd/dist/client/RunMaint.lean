/- The Maintenance client keeps a shared service contract for each endpoint. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.MembersDefs
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4800000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcdstart

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

abbrev RunMaint.spec (Member : GoString → IProp GF) : Prop :=
  ∀ (eps : GoSlice) (addrs : List GoString) (loops rounds : w64),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 →
  addrs ≠ [] → (∀ a ∈ addrs, Net.addrOk a = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
     levelTok 0 ∗ eps ↦*□ addrs ∗ ([∗list] ep ∈ addrs, Member ep) }}
    (App (App (App (Val (@! client.RunMaint)) (Val #eps)) (Val #loops)) (Val #rounds))
  {{ (r : client.Result), RET #r; levelTok 0 }}

end

end etcd_dist_client
end EtcdGrove
end Perennial

end
