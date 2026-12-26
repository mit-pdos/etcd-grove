/-
`etcdhttp.HandleDebug(mux)` (`server/etcdserver/api/etcdhttp/debug.go:27`): `mux.HandleFunc("/debug/vars", serveVars)`.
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

/-- **`HandleDebug(mux)`** registers one handler at `/debug/vars`. Nothing is said of what the handler does. -/
abbrev etcdhttp.HandleDebug.law : Prop :=
  ∀ mux : Loc, etcdhttp.registers (GF := GF) (hG := hG) go!"/debug/vars" iprop(True) mux
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HandleDebug)) (Val #mux))

end spec

end EtcdGrove
end Perennial
