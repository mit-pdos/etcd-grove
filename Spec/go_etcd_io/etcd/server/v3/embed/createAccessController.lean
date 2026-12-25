/-
`createAccessController` (`server/embed/serve.go:431`): the handler that checks a client's HTTP request. (real start-up P11, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit
public import Spec.go_uber_org.zap.Defs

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

/-- **`createAccessController(lg, s, mux)`**: a new `*accessController` holding the server and the mux, and the logger
(one that logs nothing if `lg` is nil).

Nothing is said of what it does with a request (`ServeHTTP`: the host whitelist, CORS). `embed.serve` serves it on a
listener to which no client of the deployment connects (they speak gRPC, which cmux gives to the other listener). -/
abbrev embed.createAccessController.spec : Prop :=
  ∀ (lg s mux : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.createAccessController)) (Val #lg)) (Val #s)) (Val #mux))
  {{ (ac lg' : Loc), RET #(interface.mkOk (go.GoType.PointerType accessController.ty) #ac : GoInterface);
      ac ↦ (⟨lg', s, mux⟩ : accessController) ∗ (⌜lg ≠ null ∧ lg' = lg⌝ ∨ ⌜lg = null⌝ ∗ zapLoggerOk lg') }}

end spec

end EtcdGrove
end Perennial
