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

/-- `c.SetEndpoints(eps...)` (`client/v3/client.go`) on a client not yet shared (its `endpoints`
field owned), under its `epMu`'s write lock (the guard of `chanLockR`): `c.endpoints = eps`, and
`SetEndpoints` of the resolver of every channel of the pool, which is empty here (etcd-io/etcd#21765:
`newClient` calls it before it adds the default channel; until then it called the client's resolver's
`SetEndpoints` directly), with the half of the `channels` field outside the lock (`newClient`'s,
`chanLockR`). -/
abbrev Client.SetEndpoints.spec : Prop :=
  ∀ (c mu M : Loc) (γk : GName) (esl0 : GoSlice) (sl : GoSlice) (eps : List GoString) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientF c go!"epMu" ↦□ mu ∗
      sync.isRWMutexGuard mu (chanLockR c M γk) ∗ clientF c go!"endpoints" ↦ esl0 ∗
      ownMap M dq (∅ : GMap GoString go_etcd_io.etcd.client.v3.channel) ∗ sl ↦*□ eps ∗
      clientF c go!"channels" ↦{DFrac.own (1 : Qp).half} M }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"SetEndpoints")) (Val #sl))
  {{ RET #(); clientF c go!"endpoints" ↦ sl ∗
      ownMap M dq (∅ : GMap GoString go_etcd_io.etcd.client.v3.channel) ∗
      clientF c go!"channels" ↦{DFrac.own (1 : Qp).half} M }}

end spec

end EtcdGrove
end Perennial
