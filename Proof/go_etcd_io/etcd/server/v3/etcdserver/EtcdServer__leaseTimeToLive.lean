/-
The trust boundary: `(*EtcdServer).leaseTimeToLive` (names only; the lease-read plan's S1, the
user's choice, 2026-10-31): the leader's lookup (`waitAppliedIndex`, `Lookup`, `Remaining`, `TTL`,
`Keys`, `Demoted`) and a follower's forwarding to the leader (`waitLeader`, `leasehttp`, a loop to
the request's timeout). It returns, reading its request, with what its spec's docstring argues of the
response (its header, ID, keys and unknown fields, owned; the lease-TTL facts; R-W T2, 2026-12-05,
`notes/axiom-review/leasettl-uf.md`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLive
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImplOkWitness

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `EtcdServer.leaseTimeToLive.spec` from its trust-boundary axiom `EtcdServer.leaseTimeToLive.implOk` (`ImplOk.lean`) on the body the
`Assumptions` pin the entry to (etcd-grove#94 N3, 2026-12-15; until then this was the axiom). -/
theorem EtcdServer.leaseTimeToLive.wp_proof : EtcdServer.leaseTimeToLive.spec (GF := GF) (hG := hG) := by
  intro hp s E ρ γr γl ctx cd r dq v m
  wp_start as Hpre
  wp_apply (EtcdServer.leaseTimeToLive.implOk hp s E ρ γr γl ctx cd r dq v m) $$ [$Hpre]
  iexact HΦ

/-- `EtcdServer.leaseTimeToLive.specPeer` (the contract without `leasePeersOk`) from its trust-boundary axiom
`EtcdServer.leaseTimeToLive.implOk_peerProto` (`ImplOk.lean`; narrow R1, 2026-12-21), as `wp_proof` from `implOk`. -/
theorem EtcdServer.leaseTimeToLive.wp_proofPeer : EtcdServer.leaseTimeToLive.specPeer (GF := GF) (hG := hG) := by
  intro s E ρ γr γl ctx cd r dq v m
  wp_start as Hpre
  wp_apply (EtcdServer.leaseTimeToLive.implOk_peerProto s E ρ γr γl ctx cd r dq v m) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
