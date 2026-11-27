/-
`createPostRequest(lg, u, path, body, ct, urls, from, cid)` (`util.go`; rafthttp stage 4d). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Sender

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`createPostRequest`** of a plain URL `u` and a body reader of `bs`: a `POST` to `u`'s host
at `path` with that body (and some headers): `NewRequest` does not fail (`http.NewRequest_spec`),
so its `lg.Panic` is dead; `X-Server-From` the sender's id, and (D22 J-T, W8) `X-PeerURLs` the
transport's URLs' strings (`setPeerURLsHeader`). (premise-fixes-4) Of a path starting with `/`
(`http.NewRequest_spec`'s; the callers' are constants). (http-boundary-fix, 2026-11-14) No
idempotency key (`http.noIdemKey`): Go never replays the `POST`. (etcd-io/etcd#20915, pr-nocrash
2026-11-27) Its `X-Server-Version` the caller's `sv` (until then `version.Version`), of which
nothing is required: no receiver reads more than whether it parses, and its handler may panic when
it does not. -/
abbrev rafthttp.createPostRequest.spec : Prop :=
  ∀ (lg : Loc) (u : net.url.URL) (path : GoString) (body : GoInterface) (K : http.Body)
    (ct : GoString) (urls : GoSlice) (uvs : List net.url.URL)
    (fr cid : go_etcd_io.etcd.client.pkg.v3.types.ID) (sv : GoString),
  lg ≠ null → urlPlain u → path.head? = some (W8 47) →
  -- (fmt stage 1, 2026-11-24) the peer URLs within etcd's URL length bound (`setPeerURLsHeader`'s)
  plainURLsFit uvs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      http.bodyHas body K ∗ urls ↦*□ uvs }}
    (App (App (App (App (App (App (App (App (App (Val (@! rafthttp.createPostRequest)) (Val #lg))
      (Val #u)) (Val #path)) (Val #body)) (Val #ct)) (Val #urls)) (Val #fr)) (Val #cid)) (Val #sv))
  {{ (req : Loc), RET #req; ∃ hdrs : List (GoString × GoString),
        http.reqOwn req ⟨go!"POST", u.Host', path, hdrs, K.bytes⟩ ∗ http.reqStream req K ∗
        ⌜http.hdrGet hdrs go!"X-Server-From" = types.idStr fr ∧
          (uvs ≠ [] → (∀ u ∈ uvs, http.urlRootPlain u) →
            http.hdrGet hdrs go!"X-PeerURLs" = peerURLsHdr uvs) ∧ http.noIdemKey hdrs⌝ }}

end spec

end EtcdGrove
end Perennial
