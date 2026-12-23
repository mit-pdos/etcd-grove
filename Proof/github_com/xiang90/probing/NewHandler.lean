/-
The trust boundary: `probing.NewHandler` (the handler is still opaque).
(#102) Its old post was false of Go. A time encoding error leaves the writer untouched on
normal return. See `notes/axiom-review/probe-response/` and `http.Serve_implOk`.

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `probing.NewHandler.implOk`, of that body, and
`probing.NewHandler.wp_proof` is a theorem from it. The post pins the returned `*httpHealth`, whose `ServeHTTP` it
claims (`http.handlerFor`), pinned the same way (`httpHealth.ServeHTTP.impl`). No witness: the post claims that
opaque body handles a request (a shared model of `respWriter`, `reqAt`, `handlerDone` needed,
`notes/axiom-review/pinS-http.md`).
-/
module

public import Spec.github_com.xiang90.probing.NewHandler
public import Proof.net.http.Preds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `probing.NewHandler.spec` (`Spec/github_com/xiang90/probing/NewHandler.lean`) of a body `impl` in place of the
table entry. -/
abbrev probing.NewHandler.implSpec (impl : val) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
    (App (Val impl) (Val #()))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l);
      ⌜http.handlerRegOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l)⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
        (pat : GoString),
        (□ ∀ (R : http.HReq) (γk : GName) (w : List w8),
          ⌜R.host = a ∧ http.route pats R.path = some pat⌝ → (H.proto a).resp R γk (W64 200) w) -∗
        ⌜∀ R : http.HReq, http.route pats R.path = some pat → (H.proto a).rhdr R []⌝ -∗
        http.handlerFor H a Rs pats pat
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l) }}

/-- `probing.NewHandler.implSpec` over the predicates `Q` (`http.HttpPreds`, etcd-grove#94 pinH H0). -/
abbrev probing.NewHandler.implSpecP (impl : val) (Q : http.HttpPreds GF) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
    (App (Val impl) (Val #()))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l);
      ⌜http.handlerRegOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l)⌝ ∗
      □ ∀ (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
        (pat : GoString),
        (□ ∀ (R : http.HReq) (γk : GName) (w : List w8),
          ⌜R.host = a ∧ http.route pats R.path = some pat⌝ → (H.proto a).resp R γk (W64 200) w) -∗
        ⌜∀ R : http.HReq, http.route pats R.path = some pat → (H.proto a).rhdr R []⌝ -∗
        http.handlerForP Q H a Rs pats pat
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.httpHealth.ty) #l) }}

include sem in
/-- **Trust boundary** (etcd-grove#94 batch S, 2026-12-16: of the `opaque` body `NewHandler.impl`, to which the
package's `Assumptions` pin the table entry, the returned `*httpHealth`'s `ServeHTTP` pinned to
`httpHealth.ServeHTTP.impl`; until then the axiom `probing.NewHandler.wp_proof` over the entry; rafthttp stage 6c, D39, the user's choice: the prober an axiom):
`probing.NewHandler()` (`server.go`) returns an `*httpHealth` as an `http.Handler`. Its
`ServeHTTP(w, r)` reads nothing of the request, sets no header and JSON-encodes
`Health{OK: true, Now: time.Now()}` to `w` (`json.NewEncoder(w).Encode`): the first write commits
the response with status `200` and the handler's (empty) header map, and a failed write only ends
the encoding. If the timestamp fails to marshal, Encode returns before writing. The handler
discards that error and returns the untouched writer and headers. The protocol permits the
empty 200 that the server supplies in this case (see `notes/axiom-review/probe-response/`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpPredsLit`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `probing.NewHandler.implOk_lit`. -/
axiom probing.NewHandler.implOk [_root_.Perennial.github_com.xiang90.probing.Assumptions] :
    probing.NewHandler.implSpecP (GF := GF) (hG := hG) _root_.Perennial.github_com.xiang90.probing.NewHandler.impl
      (httpPredsLit : http.HttpPreds GF)

include sem in
/-- `probing.NewHandler.implOk`'s old statement, `implSpec` of the body (`rfl` of the predicates). -/
theorem probing.NewHandler.implOk_lit [_root_.Perennial.github_com.xiang90.probing.Assumptions] :
    probing.NewHandler.implSpec (GF := GF) (hG := hG) _root_.Perennial.github_com.xiang90.probing.NewHandler.impl :=
  probing.NewHandler.implOk

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

/-- `probing.NewHandler.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem probing.NewHandler.wp_proof : probing.NewHandler.spec (GF := GF) (hG := hG) := by
  unfold probing.NewHandler.spec
  simp only [func_unfold]
  exact probing.NewHandler.implOk_lit

end link

end EtcdGrove
end Perennial
