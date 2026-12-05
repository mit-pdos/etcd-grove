/-
`endpoint.RequiresCredentials(ep)` (`client/v3/internal/endpoint/endpoint.go:122`; item 5): the
credentials requirement of a plain endpoint. Lean-first (no Rocq counterpart). Proved over its body
since rc-noax (2026-12-05; until then a trust-boundary axiom claiming one of the three requirements
for every endpoint, which `url.Parse`'s spec could not give: `notes/specs-only/ledger.md`).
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

/-- **`endpoint.RequiresCredentials(ep)` of a plain endpoint** (`plainEndpoint`: no `://` in it,
not a unix socket's) returns `CredsOptional` (2), `translateEndpoint`'s last case
(`endpoint.go:116-117`), as `endpoint.Interpret.spec`. -/
abbrev endpoint.RequiresCredentials.spec : Prop :=
  ∀ (ep : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.internal.endpoint ∗
      ⌜plainEndpoint ep⌝ }}
    (App (Val (@! go_etcd_io.etcd.client.v3.internal.endpoint.RequiresCredentials)) (Val #ep))
  {{ RET #(W64 2); True }}

end spec

end EtcdGrove
end Perennial
