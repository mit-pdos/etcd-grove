/-
`(*embed.serveCtx).close` (`server/embed/serve.go:563`). (p2-su-start, 2026-12-25) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/serveCtx__close.lean`.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.ServersChan

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open go_etcd_io.etcd.server.v3.embed (Config Etcd peerListener serveCtx)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`sctx.close()`** of a context that nothing serves (`StartEtcd` failed): `serversC` is closed, so that a range over it ends. -/
abbrev embed.serveCtx.close.spec : Prop :=
  ∀ (Lc : GoInterface → IProp GF) (lg : Loc) (u : _root_.Perennial.net.url.URL) (sc : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ embed.ownServeCtx Lc lg u sc }}
    (App (Val (sc @!! go.GoType.PointerType serveCtx.ty @!! go!"close")) (Val #()))
  {{ RET #(); embed.isClosedCtx sc }}

/-- **`sctx.close()`** of a context that `serve` serves, by `serve`'s goroutine: any number of times (after `m.Serve` returns, and deferred). The channel is
closed, what was sent on it stays to be received (`embed.isServers`). -/
abbrev embed.serveCtx.close.specServed : Prop :=
  ∀ (lg sc : Loc) (ch : GoChan) (γ : ChanNames) (γt : GName) (S : Loc → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ embed.isServeCtxBase lg sc ch γ ∗ embed.isServers γ γt S ∗ embed.ctxCloser sc γt }}
    (App (Val (sc @!! go.GoType.PointerType serveCtx.ty @!! go!"close")) (Val #()))
  {{ RET #(); embed.isCtxClosed sc γt }}

end spec
end EtcdGrove
end Perennial
