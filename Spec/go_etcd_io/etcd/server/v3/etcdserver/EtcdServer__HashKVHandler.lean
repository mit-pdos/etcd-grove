/-
`s.HashKVHandler()` (`corrupt.go:518-520`): the peer mux's `/members/hashkv` handler. Lean-first (no
Rocq counterpart); #85 hashkv3 (2026-12-05), for `etcdhttp.newPeerHandler`'s proof. Not linked: the
handler's proof takes `mvcc.api.hashByRev.law` (`store.hashByRev`'s spec, not proved yet).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerSource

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

/-- **`s.HashKVHandler()`**, with the server's fields the handler reads (`hkvSrvOk`: its cluster and
its KV, an mvcc store of names `γ`), a source of answers of a contract `Hk` at its store (`hkvAnsSrc γ Hk`; #99,
helper "http", 2026-12-19) and a reader slot of the logger's lock (`Logger()`, given back), under the thread bound
the hash storage's lock needs: a handler `Handle` accepts (`handlerRegOk`, a non-nil pointer) that, on any network
whose protocol at `a` admits its answers with `Hk`'s content (`hkvProtoOkC`; was `hkvProtoOk`), handles what the
mux routes to `PeerHashKVPath`, borrowing a level-0 token and what `hashByRev` attaches with
(`srvAttachRes`) per request. -/
abbrev EtcdServer.HashKVHandler.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (s lg : Loc) (γ : mvcc.api.MvccName) (γlv : GName) (γg : GoNames) (nv : Bool) (Hk : HkvAns GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvLgAddr s ↦□ lg ∗ zapLoggerOk lg ∗ srvLgReader s ∗ hkvSrvOk s γ ∗ hkvAnsSrc γ Hk }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"HashKVHandler")) (Val #()))
  {{ (h : GoInterface), RET #h; srvLgReader s ∗ ⌜http.handlerRegOk h⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (pats : List GoString), ⌜hkvProtoOkC (H.proto a) Hk⌝ -∗
        http.handlerFor H a iprop(▷ (levelTok 0 ∗ srvAttachRes s γg γ γlv nv)) pats hkvPath h }}

end spec

end EtcdGrove
end Perennial
