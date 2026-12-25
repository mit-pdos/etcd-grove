/-
`clientv3.NewLeaseFromLeaseClient(remote, c, keepAliveTimeout)` (`client/v3/lease.go`; item 1, the
client lease). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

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

/-- `NewLeaseFromLeaseClient(remote, c, d)` of any stub `remote` and a non-nil client (its logger and call options,
read-only): a new `*lessor` over `remote` (`lessorOver`: its channel, map, mutex and `Once`, `c.GetLogger()`,
`c.callOpts`, and the stop context `WithCancel(WithRequireLeader(context.Background()))`), which can be closed
(`lessorCloseAt`), as a `Lease`. Nothing is asked of the stub: the constructor only stores it. `NewLease`'s, a retry
client over the connection, gives `lessorAtS` (`lessorAtS_of_over`); `v3client.New`'s is the in-process server's
adapter. (Until 2026-12-25 only the first, with `retryLeaseAt` in the premise and `lessorAtS` in the post.) -/
abbrev NewLeaseFromLeaseClient.spec : Prop :=
  ∀ (remote : GoInterface) (c : Loc) (sl : GoSlice) (d : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      ⌜c ≠ null⌝ ∗ isClientLogger c ∗ clientF c go!"callOpts" ↦□ sl }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.NewLeaseFromLeaseClient))
      (Val #remote)) (Val #c)) (Val #d))
  {{ (v : GoInterface), RET #v; ∃ l : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #l⌝ ∗
      lessorOver l remote sl ∗ lessorCloseAt l }}

end spec

end EtcdGrove
end Perennial
