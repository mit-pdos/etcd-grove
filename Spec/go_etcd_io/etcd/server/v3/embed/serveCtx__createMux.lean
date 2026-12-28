/-
`serveCtx.createMux` (`server/embed/serve.go:398`): the client port's HTTP mux. (real start-up P11, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Proof.net.http.Boundary

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open go_etcd_io.etcd.server.v3.embed (serveCtx accessController)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`sctx.createMux(nil, handler)`** with no user handler registered: a new mux with `handler`, if not nil, at `/`.

Scope: no gateway (`gwmux` nil: `Config.EnableGRPCGateway` is false in the deployment, and the gateway is names only)
and an empty `userHandlers` (the deployment sets no `Config.UserHandlers`, no profiler and no debug log level). Go
panics (`ServeMux.Handle`) if a user handler has a bad or a conflicting pattern, so a wider scope needs what the
patterns are. `handler` must be one `Handle` accepts (not a nil `HandlerFunc`). -/
abbrev embed.serveCtx.createMux.spec : Prop :=
  ∀ (sctx mh : Loc) (dq dm : DFrac) (handler : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗
      structFieldRef serveCtx go!"userHandlers" sctx ↦{dq} mh ∗ mh ↦${dm} (∅ : GMap GoString GoInterface) ∗
      ⌜handler = GoInterface.nil ∨ http.handlerRegOk handler⌝ }}
    (App (App (Val (sctx @!! go.GoType.PointerType serveCtx.ty @!! go!"createMux")) (Val #(null : Loc))) (Val #handler))
  {{ (m : Loc), RET #m;
      (∃ regs : List (GoString × GoInterface), http.muxOwn m regs ∗
        ⌜(handler = GoInterface.nil → regs = []) ∧ (handler ≠ GoInterface.nil → regs = [(go!"/", handler)])⌝) ∗
      structFieldRef serveCtx go!"userHandlers" sctx ↦{dq} mh ∗ mh ↦${dm} (∅ : GMap GoString GoInterface) }}

end spec

end EtcdGrove
end Perennial
