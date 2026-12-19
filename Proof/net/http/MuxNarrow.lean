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

/-- `mux_handlerOk_specNarrowP` at the literal record, in `Boundary.lean`'s vocabulary (`mux_handlerOk_spec`'s, with the
`307` clause asked only where Go redirects). -/
def mux_handlerOk_specN (H : HttpNet GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (a : GoString) (Rs : IProp GF),
    ⊢ muxOwn (GF := GF) m regs -∗
      ([∗list] reg ∈ regs, handlerFor H a Rs (regs.map Prod.fst) reg.1 reg.2) -∗
      (□ ∀ (R : HReq) (γk : GName) (w : List w8),
        ⌜muxRoute (regs.map Prod.fst) R = none⌝ → (H.proto a).req R γk -∗
          (⌜w = notFoundBody⌝ → (H.proto a).resp R γk (W64 404) w) ∗
          (⌜muxRedirects (regs.map Prod.fst) R = true ∧ muxRedirBody w⌝ → (H.proto a).resp R γk (W64 307) w)) -∗
      ⌜∀ (R : HReq) (loc : GoString), muxRoute (regs.map Prod.fst) R = none →
        (H.proto a).rhdr R [] ∧ (H.proto a).rhdr R (hdrSet [] go!"Location" loc)⌝ -∗
      handlerOk H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m)

/-- The narrowed law gives `mux_handlerOk_specN` (`rfl` of the predicates, as `mux_handlerOk_ok`). -/
theorem mux_handlerOk_specN_of_law (hL : muxRedirectNarrow.law (GF := GF)) (H : HttpNet GF) :
    mux_handlerOk_specN H :=
  hL H

/-- **The mux's dispatch, by cases on the narrowed law** (#99 mux, 2026-12-20; NOT an axiom: a theorem from the current
axiom `mux_handlerOk_ok` and, when it holds, the narrowed law): `mux_handlerOk_spec` with the `307` clause asked only of
a request Go redirects IF the narrowed law holds (`muxRedirectNarrow.law → muxRedirects … = true`). A protocol whose
clauses are conditional on the law (raft's length clause at `/members/hashkv`, `raftMuxL`) meets this premise where it
cannot meet the current axiom's. -/
def mux_handlerOk_specE (H : HttpNet GF) : Prop :=
  _root_.Perennial.net.http.godebugHttpmuxgo121 ≠ go!"1" →
  ∀ (m : Loc) (regs : List (GoString × GoInterface)) (a : GoString) (Rs : IProp GF),
    ⊢ muxOwn (GF := GF) m regs -∗
      ([∗list] reg ∈ regs, handlerFor H a Rs (regs.map Prod.fst) reg.1 reg.2) -∗
      (□ ∀ (R : HReq) (γk : GName) (w : List w8),
        ⌜muxRoute (regs.map Prod.fst) R = none⌝ → (H.proto a).req R γk -∗
          (⌜w = notFoundBody⌝ → (H.proto a).resp R γk (W64 404) w) ∗
          (⌜(muxRedirectNarrow.law (GF := GF) → muxRedirects (regs.map Prod.fst) R = true) ∧ muxRedirBody w⌝ →
            (H.proto a).resp R γk (W64 307) w)) -∗
      ⌜∀ (R : HReq) (loc : GoString), muxRoute (regs.map Prod.fst) R = none →
        (H.proto a).rhdr R [] ∧ (H.proto a).rhdr R (hdrSet [] go!"Location" loc)⌝ -∗
      handlerOk H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m)

/-- Go's `404` body is short. -/
theorem notFoundBody_len : notFoundBody.length < 2 ^ 60 := by
  unfold notFoundBody; decide

/-- `muxRedirects` is false at `/members/hashkv` for a pattern list without `/members/hashkv/`: the path is clean and
its trailing-slash form is no pattern. -/
theorem muxRedirects_hkv (pats : List GoString) (R : HReq) (hp : R.path = go!"/members/hashkv")
    (hn : go!"/members/hashkv/" ∉ pats) : muxRedirects pats R = false := by
  unfold muxRedirects slashRedir
  rw [hp]
  have h1 : pats.contains (go!"/members/hashkv" ++ [W8 47]) = false := by
    rw [show go!"/members/hashkv" ++ [W8 47] = go!"/members/hashkv/" by decide]
    cases h : pats.contains go!"/members/hashkv/" with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp h) hn
  have h2 : cleanPath go!"/members/hashkv" = true := by
    unfold cleanPath
    rw [show (List.drop 1 go!"/members/hashkv").splitOn (W8 47) = [go!"members", go!"hashkv"] by
      simp only [List.drop, List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend,
        List.splitOnPPrepend_cons_eq_ite, List.splitOnPPrepend_nil]
      decide]
    decide
  simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.or_false]

end narrow

section either
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **`mux_handlerOk_specE` holds** (see its docstring): by cases on the narrowed law; if it holds, the narrowed spec
(`mux_handlerOk_specN_of_law`); if not, the current axiom (`mux_handlerOk_ok`), whose `307` premise is then the
premise's. -/
theorem mux_handlerOk_either [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : mux_handlerOk_specE H := by
  intro hgo m regs a Rs
  by_cases hL : muxRedirectNarrow.law (GF := GF)
  · iintro Hm Hr #Hd %hh
    iapply (mux_handlerOk_specN_of_law hL H hgo m regs a Rs) $$ Hm Hr
    · iintro !> %R %γk %w %hR Hq
      ihave ⟨H4, H3⟩ := Hd $$ %R %γk %w %hR Hq
      isplitl [H4]
      · iexact H4
      · iintro %h
        iapply H3
        ipureintro; exact ⟨fun _ => h.1, h.2⟩
    · ipureintro; exact hh
  · iintro Hm Hr #Hd %hh
    iapply (mux_handlerOk_ok H hgo m regs a Rs) $$ Hm Hr
    · iintro !> %R %γk %w %hR Hq
      ihave ⟨H4, H3⟩ := Hd $$ %R %γk %w %hR Hq
      isplitl [H4]
      · iexact H4
      · iintro %h
        iapply H3
        ipureintro; exact ⟨fun hl => absurd hl hL, h⟩
    · ipureintro; exact hh

end either

end http
end EtcdGrove
end Perennial

end
