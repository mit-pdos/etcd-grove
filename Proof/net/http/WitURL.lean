/-
**`URLString_okP`'s witness** (etcd-grove#94 pinH H1v, 2026-12-16; consistency-only, `Interp.lean`). `URLString_okP`
(`AxiomsCore.lean`) says what the translated `url.URL.String` returns for a URL of only the scheme `http`, a host and
a path, `urlOf host path`; under `urlOf.interp` (`InterpURL.lean`: `net.url.urlStrOf`, go1.27.3
`net/url/url.go:798-872`) that is a theorem of the translated body: `URL.String.spec` (`Spec/net/url/URL__String.lean`,
proved in `Proof/net/url/URL__String.lean`, linked as `net.url.URL.String.wp` in `Proof/net/url/Results.lean`), a
hypothesis pinned by `net.url.Assumptions`. Its precondition `isPkgInit pkg_id.net.url` (added to `URLString_specP`
for this witness, 2026-12-16: `String`'s `escape` reads net/url's character table `table`, `url.go:80-82`, whose
points-to only the package fact `urlInit` gives) is the axiom's.
-/
module

public import Proof.net.http.AxiomsCore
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

/-- `URLString_okP`'s statement with `httpPredsLit` read as `httpPredsInterp`, from the translated `URL.String`'s
spec. -/
theorem URLString_okP_witness [_root_.Perennial.net.url.Assumptions]
    (wp_String : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    URLString_specP (httpPredsInterp : HttpPreds GF) := by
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
