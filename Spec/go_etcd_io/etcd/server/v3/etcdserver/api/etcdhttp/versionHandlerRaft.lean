/-
**Interim trust boundary (#85 S6, h33, 2026-12-05; reviewed `notes/axiom-review/peer-routes-s6.md`, approved #85
7431609045; not linked)**: the peer mux's `/version` route at the raft
network's protocol. `versionHandler(s, serveVersion)` (`server/etcdserver/api/etcdhttp/version.go:34-47`) at `s` the
server `sp` returns a function that handles what the mux routes to `/version` on the member's peer address `pa`
(`http.handlerFnFor (raftHttpNet (netRh γn)) pa`), each request borrowing a reader slot of `sp.bemu` and **a reader
token of `sp`'s store** (`mvccReaders γ 1`, `verStoreOk sp γ`), both given back, the two lent under a later
(`iprop(▷ (srvBemuReader sp ∗ mvccReaders γ 1))`; #85 h39, 2026-12-05, coordinator-E #85 7432141209, ledger: the
peer mux lends them from the gRPC run pool, whose item is not timeless; the review's addendum,
`notes/axiom-review/peer-routes-s6.md`, branch `axiom/peer-routes-s6-later` `3d6aafdf1c`: survives). The token is not read by the code:
it is the witness that `sp.Cleanup()` has not closed the backend (see the axiom's docstring,
`Proof/.../etcdhttp/versionHandlerRaft.lean`). A second spec of `versionHandler` beside its proved `.spec`
(`versionHandler.specRaft_of_spec`, `RouteAxCheck.lean`: implied by it); not `EtcdServer.StorageVersion.spec`, which is
false of the fork after `Cleanup` (`notes/version-handler-bemu.md`, item (1)(b)). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.RouteAxDefs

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- See the file header. -/
abbrev etcdhttp.versionHandler.specRaft : Prop :=
  ∀ (γn : NetNames GF) (pa : GoString) (sp lg : Loc) (γ : mvcc.api.MvccName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗
      □ etcdhttp.verSrvOk sp ∗ srvLgAddr sp ↦□ lg ∗ zapLoggerOk lg ∗ etcdhttp.verStoreOk sp γ }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.versionHandler))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty)
        #sp)))
      (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVersion)))
  {{ (f : GoFunc), RET #f;
      ⌜f ≠ func.nil⌝ ∗ □ ∀ pats : List GoString,
        http.handlerFnFor (raftHttpNet (netRh γn)) pa iprop(▷ (srvBemuReader sp ∗ mvcc.api.mvccReaders γ 1))
          pats etcdhttp.verPath f }}

end spec

end EtcdGrove
end Perennial
