/-
`probing.NewHandler()`: the trust boundary (`github.com/xiang90/probing` is names-only; rafthttp
stage 6c, `Transport.Handler`'s prober handler, D39: the prober an axiom). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.net.http.Boundary
public import GeneratedProof.github_com.xiang90.probing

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

/-- **`probing.NewHandler()`**: a handler, for any network `H`, of the requests to `a` routed to
`pat` whose protocol allows any `200` response with no header set (`http.handlerFor`). (etcd-grove#94 batch S,
2026-12-16) The handler is an `*httpHealth` (`server.go:9-11` at probing `a49e3df8f510`: `return &httpHealth{}`, its
only return): the post pins its type, so that the `ServeHTTP` `http.handlerFor` claims is `(*httpHealth).ServeHTTP`
(`server.go:21`, pinned by the package's `Assumptions`); until then the handler's dynamic type was unconstrained and
its `ServeHTTP` any table entry. -/
abbrev probing.NewHandler.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
    (App (Val (@! _root_.Perennial.github_com.xiang90.probing.NewHandler)) (Val #()))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l);
      -- (sweep repairs 1, B3) a handler `Handle` accepts (`&httpHealth{}`)
      ⌜http.handlerRegOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l)⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
        (pat : GoString),
        (□ ∀ (R : http.HReq) (γk : GName) (w : List w8),
          ⌜R.host = a ∧ http.route pats R.path = some pat⌝ → (H.proto a).resp R γk (W64 200) w) -∗
        ⌜∀ R : http.HReq, http.route pats R.path = some pat → (H.proto a).rhdr R []⌝ -∗
        http.handlerFor H a Rs pats pat
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l) }}

end spec

end EtcdGrove
end Perennial
