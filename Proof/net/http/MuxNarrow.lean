/-
**The narrowed mux dispatch, as a named law** (#99 boot7, 2026-12-20; the #99 lead's text, approved, posted to
coordinator-E as #99 7876579717). Lean-first. A defs module: one definition and one `Prop`, NOT an axiom.

The trusted `mux_handlerOk_okP` (`AxiomsCore.lean`) asks, for every request `R` the mux does not route
(`muxRoute pats R = none`: no route, or a redirect), the protocol to admit a `404` AND a `307` with any
`muxRedirBody w` (unbounded). Go's `ServeMux` (`net/http/server.go`, `ServeMux.findHandler`, `cleanPath`)
answers `307` only to a request it redirects: a clean path matching a `p/` pattern's trailing-slash redirect
(`slashRedir`), or a non-`CONNECT` request with an unclean path. `mux_handlerOk_specNarrowP` is
`mux_handlerOk_specP` with the `307` clause asked only there (`muxRedirects … = true`); its premise asks less, so it
claims more, and the current axiom's statement follows from it. Evidence: `examples/premisefix/httpmux`
`TestHashKVNoRedirect` (`3834dd70648`). `muxRedirectNarrow.law` is it at the literal predicate record, the
proposed replacement of `mux_handlerOk_okP`, carried as the peers field of the #99 bundle
(`CorruptionCheck.corruptLinks.law`) until E rules.
-/
module

public import Proof.net.http.AxiomsCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section narrow
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- Go's `ServeMux` redirects `R` (`findHandler`): the trailing-slash redirect, or an unclean path, not CONNECT. -/
def muxRedirects (pats : List GoString) (R : HReq) : Bool :=
  slashRedir pats R.path || (R.meth != go!"CONNECT" && !cleanPath R.path)

/-- `mux_handlerOk_specP` with its `307` clause asked only for a request Go redirects (see the file header). -/
def mux_handlerOk_specNarrowP (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (a : GoString) (Rs : IProp GF),
    ⊢ Q.muxOwn m regs -∗
      ([∗list] reg ∈ regs, handlerForP Q H a Rs (regs.map Prod.fst) reg.1 reg.2) -∗
      (□ ∀ (R : HReq) (γk : GName) (w : List w8),
        ⌜muxRoute (regs.map Prod.fst) R = none⌝ → (H.proto a).req R γk -∗
          (⌜w = notFoundBody⌝ → (H.proto a).resp R γk (W64 404) w) ∗
          (⌜muxRedirects (regs.map Prod.fst) R = true ∧ muxRedirBody w⌝ → (H.proto a).resp R γk (W64 307) w)) -∗
      ⌜∀ (R : HReq) (loc : GoString), muxRoute (regs.map Prod.fst) R = none →
        (H.proto a).rhdr R [] ∧ (H.proto a).rhdr R (hdrSet [] go!"Location" loc)⌝ -∗
      handlerOkP Q H a Rs (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty) #m)

/-- **The narrowed mux law** (see the file header): a `Prop`, the #99 bundle's peers field; not an axiom. -/
abbrev muxRedirectNarrow.law : Prop :=
  ∀ H : HttpNet GF, mux_handlerOk_specNarrowP (httpPredsLit : HttpPreds GF) H

end narrow

end http
end EtcdGrove
end Perennial

end
