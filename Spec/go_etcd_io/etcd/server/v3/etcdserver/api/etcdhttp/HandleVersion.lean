/-
`etcdhttp.HandleVersion(mux, server)` (`server/etcdserver/api/etcdhttp/version.go:30`): `mux.HandleFunc("/version", versionHandler(server, serveVersion))`.
Lean-first (real start-up, 2026-12-25; until 2026-12-26 in `embed/ServeClientsLaws.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RegisterDefs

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

/-- **`HandleVersion(mux, server)`** registers one handler at `/version`. It calls nothing of `server`; the handler would, so nothing is asked of it. -/
abbrev etcdhttp.HandleVersion.law : Prop :=
  ∀ (mux : Loc) (server : GoInterface), etcdhttp.registers (GF := GF) (hG := hG) go!"/version" iprop(True) mux
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleVersion)) (Val #mux)) (Val #server))

end spec

end EtcdGrove
end Perennial
