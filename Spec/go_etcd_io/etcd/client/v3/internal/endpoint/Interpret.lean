/-
`endpoint.Interpret(ep)` (`client/v3/internal/endpoint/endpoint.go:131`; #81 group D, 2026-12-03):
the address and server name of an endpoint, here a plain one. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`endpoint.Interpret(ep)` of a plain endpoint** (no `://` in it, not a unix socket's: the
client's `plainEndpoint`) returns `ep` as both its address and its server name
(`translateEndpoint`'s last case, `endpoint.go:116-117`). -/
abbrev endpoint.Interpret.spec : Prop :=
  ∀ (ep : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.endpoint ∗
      ⌜¬ (go!"://" <:+: ep) ∧ ¬ (go!"unix:" <+: ep) ∧ ¬ (go!"unixs:" <+: ep)⌝ }}
    (App (Val (@! go_etcd_io.etcd.client.v3.internal.endpoint.Interpret)) (Val #ep))
  {{ RET (PairV #ep #ep); True }}

end spec

end EtcdGrove
end Perennial
