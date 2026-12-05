/-
`s.DowngradeEnabledHandler()` (`server.go:663-669`): the peer mux's `/downgrade/enabled` handler.
Lean-first (no Rocq counterpart); #85 (2026-12-04), for `NewPeerHandler_dist`'s proof.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PeerHandlerDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.DowngradeEnabledHandler()`**, with the server's fields the handler reads (`dgSrvOk`) and a
reader slot of the logger's lock (`Logger()`, given back): a handler `Handle` accepts
(`handlerRegOk`, a non-nil pointer) that, on any network whose protocol at `a` admits its answers
(`dgProtoOk`), handles what the mux routes to `DowngradeEnabledPath`, borrowing the read loop's
reader slot (`srvReadReader`) per request, under a later (#85 h39,
2026-12-05, ledger: the peer mux lends it from the gRPC run pool, whose item is not timeless, so only as
`▷ srvReadReader`; the handler's call is a step before it read-locks the read loop's lock). -/
abbrev EtcdServer.DowngradeEnabledHandler.spec : Prop :=
  ∀ (s lg : Loc) (γr : ReadNames) (F : List EntryModel → KVState),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ dgSrvOk s γr F }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"DowngradeEnabledHandler"))
      (Val #()))
  {{ (h : GoInterface), RET #h; srvLgReader s ∗ ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (pats : List GoString), ⌜dgProtoOk (H.proto a)⌝ -∗
        http.handlerFor H a iprop(▷ srvReadReader s γr) pats dgPath h }}

end spec

end EtcdGrove
end Perennial
