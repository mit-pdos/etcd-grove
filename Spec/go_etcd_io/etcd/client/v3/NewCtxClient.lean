/-
`clientv3.NewCtxClient(ctx, opts...)` (`client/v3/client.go`; the in-process client of `v3client.New`, real
start-up P9). Lean-first (no Rocq counterpart).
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

/-- `NewCtxClient(ctx, opts...)` of a context that is never done (`context.ctxBg`: `Background()`) or any context,
with options that only set the logger (`clientOptOk`: the package exports one such option, `WithZapLogger`): a new
client with no connection, no call options, a zap logger (the options', or zap's no-op one), and a context of its own
under `ctx` with its cancel function (`ctxClientCore`); its six API fields are nil and the caller's to set
(`ctxClientUnset`). A method on an API field that is still nil panics, which is why the caller gets their
ownership and no claim that the client can be used. -/
abbrev NewCtxClient.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (sl : GoSlice) (fs : List GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      (context.ctxBg ctx ∨ ∃ cd, context.isContext ctx cd) ∗ sl ↦*□ fs ∗ [∗list] f ∈ fs, clientOptOk f }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewCtxClient)) (Val #(GoInterface.ok ctx))) (Val #sl))
  {{ (c : Loc), RET #c; ctxClientCore c ∗ ctxClientUnset c }}

end spec

end EtcdGrove
end Perennial
