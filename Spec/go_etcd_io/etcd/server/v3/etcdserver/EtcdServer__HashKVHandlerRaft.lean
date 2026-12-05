/-
**DRAFT interim trust boundary (#85 S6, h33, 2026-12-05; not linked)**: the peer mux's `/members/hashkv` route at
the raft network's protocol. `s.HashKVHandler()` (`server/etcdserver/corrupt.go:518-520`) is
`EtcdServer.HashKVHandler.spec` with the network fixed to the raft network's (`raftHttpNet (netRh γn)`, at the
member's peer address `pa`), where `hkvProtoOk` holds (`hkvProtoOk_raft`): the handler handles what the mux routes
to `PeerHashKVPath`, each request borrowing a level-0 token and a reader token of the store, both given back.
Implied by `EtcdServer.HashKVHandler.spec` (`EtcdServer.HashKVHandler.specRaft_of_spec`, `etcdhttp/RouteAxCheck.lean`),
which is proved (`EtcdServer.HashKVHandler.wp_proof`, `hashKVHandler.ServeHTTP.wp_proof`) over the one unproved
`mvcc.store.hashByRev.spec`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs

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

/-- See the file header. -/
abbrev EtcdServer.HashKVHandler.specRaft : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (γn : NetNames GF) (pa : GoString) (s lg : Loc) (γ : mvcc.api.MvccName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ hkvSrvOk s γ }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"HashKVHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; srvLgReader s ∗ ⌜http.handlerRegOk h⌝ ∗
      □ ∀ pats : List GoString,
        http.handlerFor (raftHttpNet (netRh γn)) pa iprop(levelTok 0 ∗ mvcc.api.mvccReaders γ 1) pats hkvPath h }}

end spec

end EtcdGrove
end Perennial
