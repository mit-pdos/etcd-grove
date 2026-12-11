/- Lean-first (no Rocq counterpart).

`server.bootOnlyClass(d)` (`examples/etcd/dist/server`): on the deployment held by the Go value `v`
(`deploymentRepr`), `true` only if `d` is of the boot-only theorem's class (theorem A's): auth off, no lease
mode (no `authLease`, `leaseCatchup`, `leaseExpiry` or `leaseTiming` workload: `lmOf d = .none`) and no auto-compactor
(retention `0`).
-/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Repr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.DeploymentClass

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- See the file header. -/
abbrev bootOnlyClass.spec : Prop :=
  ∀ (v : deployment.Deployment) (d : Deployment),
  {{ deploymentRepr (GF := GF) v d }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.bootOnlyClass)) (Val #v))
  {{ (b : Bool), RET #b;
      ⌜b = true → d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0⌝ }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial

end
