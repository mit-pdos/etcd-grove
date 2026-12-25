/-
`embed.configureHTTPServer(srv, cfg)` (`server/embed/serve.go:301`). (real start-up P11, 2026-12-25) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`configureHTTPServer(srv, cfg)`**, of a server not served yet and any configuration: it only sets `srv.HTTP2`, to new settings. -/
abbrev embed.configureHTTPServer.spec : Prop :=
  ∀ (s : Loc) (sv : _root_.Perennial.net.http.Server) (cfg : _root_.Perennial.go_etcd_io.etcd.server.v3.config.ServerConfig),
  {{ (s ↦ sv : IProp GF) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.embed.configureHTTPServer)) (Val #s)) (Val #cfg))
  {{ (l : Loc) (h2 : _root_.Perennial.net.http.HTTP2Config), RET #(); s ↦ { sv with HTTP2' := l } ∗ l ↦ h2 }}

end spec

end EtcdGrove
end Perennial
