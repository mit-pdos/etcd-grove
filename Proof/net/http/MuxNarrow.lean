/-
**The narrowed mux dispatch, as a named law** (#99 boot7, 2026-12-20; the #99 lead's text, #99 7876579717). Lean-first.
A defs module.

(#99 gate (B3), 2026-12-19) The narrowing is now the trusted text itself: `mux_handlerOk_specP`'s `307` clause
(`AxiomsCore.lean`) is asked only for a request Go's `ServeMux` redirects (`muxRedirects`, `Boundary.lean`), so
`muxRedirectNarrow.law` (the axiom's statement at the literal record, at every `HttpNet`) holds by the axiom
(`muxRedirectNarrow_law_holds`). Until then this module stated the narrowed spec (`mux_handlerOk_specNarrowP`) as a
`Prop` carried as a premise. `mux_handlerOk_specE` (the spec with the `307` clause conditional on the law) stays the
form the peer muxes' proofs use.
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

/-- **The narrowed mux law** (see the file header): the axiom `mux_handlerOk_okP`'s statement at every `HttpNet`. -/
abbrev muxRedirectNarrow.law : Prop :=
  ∀ H : HttpNet GF, mux_handlerOk_specP (httpPredsLit : HttpPreds GF) H

/-- **The narrowed mux law holds**, by the axiom. -/
theorem muxRedirectNarrow_law_holds [_root_.Perennial.net.http.Assumptions] : muxRedirectNarrow.law (GF := GF) :=
  fun H => mux_handlerOk_okP H

/-- **The mux's dispatch, with its `307` clause conditional on the narrowed law** (#99 mux, 2026-12-20): `mux_handlerOk_spec`
with the `307` clause asked only of a request Go redirects IF the narrowed law holds (`muxRedirectNarrow.law →
muxRedirects … = true`). The form the peer muxes' proofs use: a protocol whose clauses are conditional on the law (raft's
length clause at `/members/hashkv`, `raftMuxL`) meets this premise. -/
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
/-- **`mux_handlerOk_specE` holds**, from the axiom (`mux_handlerOk_ok`): its `307` premise is the premise's, the law
holding (`muxRedirectNarrow_law_holds`). -/
theorem mux_handlerOk_either [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) : mux_handlerOk_specE H := by
  intro hgo m regs a Rs
  iintro Hm Hr #Hd %hh
  iapply (mux_handlerOk_ok H hgo m regs a Rs) $$ Hm Hr
  · iintro !> %R %γk %w %hR Hq
    ihave ⟨H4, H3⟩ := Hd $$ %R %γk %w %hR Hq
    isplitl [H4]
    · iexact H4
    · iintro %h
      iapply H3
      ipureintro; exact ⟨fun _ => h.1, h.2⟩
  · ipureintro; exact hh

end either

end http
end EtcdGrove
end Perennial

end
