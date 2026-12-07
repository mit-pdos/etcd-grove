/-
Proof of `RunLeaseTiming.spec`: not yet (`sorry`). It is the lease-timing workload's proof
(`notes/lease-timing-scw-proof.md`): `leasetiming.Run`'s, over the client-level lease spec, then `Tally`'s.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseTiming

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

theorem RunLeaseTiming.wp_proof : RunLeaseTiming.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
