/-
`c.SetEndpoints(eps...)` (`client/v3/client.go`; item 5, client construction: `newClient` sets the
configured endpoints). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `c.SetEndpoints(eps...)` (the endpoints `eps`, read-only) on a client whose `epMu` guards
nothing of the proof's (`isRWMutexGuard` of `True`), with no leader tracker (`leaderTracker` nil, read-only:
the default balancer's), whose resolver is not dialed yet: the client's `endpoints` (a fresh copy) and the
resolver's are `eps`. (pr-nocrash/etcd-22328, etcd-io/etcd#22328: an `eps` equal to the client's current
endpoints `ceps0` is a no-op, so the premise that the resolver then has them already; the client's
`endpointGeneration` advances, otherwise.) -/
abbrev Client.SetEndpoints.spec : Prop :=
  ∀ (c mu r : Loc) (esl0 : GoSlice) (ceps0 eps0 : List GoString) (g0 : w64) (sl : GoSlice)
    (eps : List GoString),
  (ceps0 = eps → eps0 = eps) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientF c go!"epMu" ↦□ mu ∗
      sync.isRWMutexGuard mu (fun _ => iprop(True)) ∗ clientF c go!"endpoints" ↦ esl0 ∗
      esl0 ↦*□ ceps0 ∗ clientF c go!"endpointGeneration" ↦ g0 ∗
      clientF c go!"leaderTracker" ↦□ (null : Loc) ∗
      clientF c go!"resolver" ↦□ r ∗ etcdResolverOwn r eps0 ∗ sl ↦*□ eps }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"SetEndpoints")) (Val #sl))
  {{ RET #(); ∃ (sl' : GoSlice) (g : w64), clientF c go!"endpoints" ↦ sl' ∗ sl' ↦*□ eps ∗
      clientF c go!"endpointGeneration" ↦ g ∗ etcdResolverOwn r eps }}

end spec

end EtcdGrove
end Perennial
