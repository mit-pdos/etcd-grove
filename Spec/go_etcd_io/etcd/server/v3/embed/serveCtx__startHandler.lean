/-
`(*embed.serveCtx).startHandler(errHandler, handler)` (`server/embed/serve.go:84`). (p2-su-start, 2026-12-24) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Goroutines

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`sctx.startHandler(errHandler, handler)`**: runs `handler` in a goroutine of the serve context's wait group, and gives its result to
`errHandler`, if that is not nil. What the two leave, `R`, is for the one who waits. The handler has the thread's tokens above level `0`; `Q err` is
what it leaves with its result `err`, for the error handler. (Both cases of `errHandler` are asked for, so that a caller passing a method value need
not know that it is not nil.) -/
abbrev embed.serveCtx.startHandler.spec : Prop :=
  ∀ (sctx : Loc) (errh h : GoFunc) (P R : IProp GF) (Q : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      embed.ownGroup (structFieldRef go_etcd_io.etcd.server.v3.embed.serveCtx go!"wg" sctx) P ∗ levelTok 1 ∗
      (threadTokFrom 1 -∗ WP (App (Val #h) (Val #())) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗ threadTokFrom 1 ∗ Q err }}) ∗
      (∀ err : GoInterface, threadTokFrom 1 -∗ Q err -∗
        ((⌜errh = func.nil⌝ -∗ threadTokFrom 1 ∗ R) ∧
          (⌜errh ≠ func.nil⌝ -∗ WP (App (Val #errh) (Val #err)) {{ v, ⌜v = #()⌝ ∗ threadTokFrom 1 ∗ R }}))) }}
    (App (App (Val (sctx @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.serveCtx.ty @!! go!"startHandler")) (Val #errh)) (Val #h))
  {{ RET #(); embed.ownGroup (structFieldRef go_etcd_io.etcd.server.v3.embed.serveCtx go!"wg" sctx) iprop(P ∗ R) ∗ levelTok 1 }}

end spec

end EtcdGrove
end Perennial
