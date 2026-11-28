/-
`c.connectionPoolClosedError()` (`client/v3/channel_pool.go`, etcd-io/etcd#21765). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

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

/-- `c.connectionPoolClosedError()` on a client whose context's `Err()` returns client errors
(`clientCtxErrs`): its context's error if any, else grpc's `Canceled` status error; either way the
pool's closed error (`poolClosedErr`). -/
abbrev Client.connectionPoolClosedError.spec : Prop :=
  ∀ (c : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ clientCtxErrs c }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"connectionPoolClosedError"))
      (Val #()))
  {{ (err : GoInterface), RET #err; poolClosedErr err }}

end spec

end EtcdGrove
end Perennial
