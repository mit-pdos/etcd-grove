/-
**`URLString_okP`'s witness, under net/url's initialization** (etcd-grove#94 pinH H1v, 2026-12-16;
consistency-only, `Interp.lean`). `URLString_okP` (`Axioms.lean`) says what the translated `url.URL.String` returns
for a URL of only the scheme `http`, a host and a path, `urlOf host path`; under `urlOf.interp`
(`InterpURL.lean`: `net.url.urlStrOf`, go1.27.3 `net/url/url.go:798-872`) that is a theorem of the translated body
(`URL.String.spec`, `Spec/net/url/URL__String.lean`, proved in `Proof/net/url/URL__String.lean`, linked as
`net.url.URL.String.wp` in `Proof/net/url/Results.lean`), **given `isPkgInit pkg_id.net.url`**: `String` escapes the
host and the path (`escape`, `shouldEscape`), which read net/url's character table `table` (`url.go:80-82`), whose
points-to only the package's initialization fact gives (`urlInit`, `Proof/net/url/PkgInit.lean`).

`URLString_specP`'s precondition is only `p ↦{dq} u`: no reading of the opaques proves it over the translated body
(a load of `table` without its points-to is stuck), so its witness `URLString_okP_witness` needs the axiom restated
with `isPkgInit pkg_id.net.url` in the precondition (every caller's package imports net/url, so `iPkgInit` gives
it). Until then this file proves that restated statement, `URLString_okP_witness_ofInit`.
-/
module

public import Proof.net.http.Axioms
public import Proof.net.http.InterpAll
public import Spec.net.url.URL__String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

section wit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `URLString_specP httpPredsInterp` with `isPkgInit pkg_id.net.url` added to the precondition, from the translated
`URL.String`'s spec. -/
theorem URLString_okP_witness_ofInit [_root_.Perennial.net.url.Assumptions]
    (wp_String : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    ∀ (p : Loc) (dq : DFrac) (u : _root_.Perennial.net.url.URL),
    u.Scheme' = go!"http" → u.Opaque' = "" → u.User' = null → u.Fragment' = "" →
    u.RawQuery' = "" → u.RawPath' = "" → u.RawFragment' = "" → u.ForceQuery' = false →
    u.OmitHost' = false →
    ⊢ {{ (isPkgInit (PROP := IProp GF) pkg_id.net.url ∗ p ↦{dq} u : IProp GF) }}
        (App (Val (p @!! go.GoType.PointerType _root_.Perennial.net.url.URL.ty @!! go!"String"))
          (Val #()))
      {{ RET #((httpPredsInterp : HttpPreds GF).urlOf u.Host' u.Path'); p ↦{dq} u }} := by
  intro p dq u hs ho hu hf hq hr _ hfq hoh
  have he : stringToGoString "" = [] := by simp [stringToGoString]
  rw [he] at ho hf hq hr
  have hres : (httpPredsInterp : HttpPreds GF).urlOf u.Host' u.Path' =
      _root_.Perennial.net.url.urlStringF u :=
    (_root_.Perennial.net.url.urlStringF_http u hs hr hq hfq).symm
  rw [hres]
  have h := wp_String p dq u (by rw [hs]; decide) ho hu hoh hf
  iintro !>
  iapply h

end wit

end http
end EtcdGrove
end Perennial
