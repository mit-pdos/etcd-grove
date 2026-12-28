/-
`url.URL.String` of a URL of only the scheme `http` and a plain host (`URLStringPlain_spec`, `Boundary.lean`), from the
translated body's spec, `URL.String.spec` (`Spec/net/url/URL__String.lean`): the host has no byte that `escape` changes, and
the path is empty. Linked in `URLStringPlainLinked.lean`.
-/
module

public import Proof.net.http.Boundary
public import Spec.net.url.URL__String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode

/-- `escape` keeps a host byte that needs no escape. -/
theorem shouldEscapeRef_host (c : w8) (hc : hostByteNoEscape c) :
    _root_.Perennial.net.url.shouldEscapeRef c _root_.Perennial.net.url.mHost = false := by
  have h : ∀ n : Fin 256, hostByteNoEscape (W8 (n.val : Int)) →
      _root_.Perennial.net.url.shouldEscapeRef (W8 (n.val : Int)) _root_.Perennial.net.url.mHost = false := by
    unfold hostByteNoEscape; decide +kernel
  have h2 := h ⟨c.toNat, by have := c.isLt; omega⟩
  have h3 : W8 ((c.toNat : Nat) : Int) = c := by word
  simp only [h3] at h2
  exact h2 hc

/-- `escape` of a plain host is the host. -/
theorem escapeF_plainHost (l : List w8) (h : ∀ c ∈ l, hostByteNoEscape c) :
    _root_.Perennial.net.url.escapeF l _root_.Perennial.net.url.mHost = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have ih' := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    unfold _root_.Perennial.net.url.escapeF at ih' ⊢
    rw [List.flatMap_cons, ih', shouldEscapeRef_host c (h c (List.mem_cons_self ..))]
    simp [_root_.Perennial.net.url.mHost, _root_.Perennial.net.url.mQueryComponent]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `urlStringF` of a plain URL. -/
theorem urlStringF_plain (u : _root_.Perennial.net.url.URL) (h : urlRootPlain u) :
    _root_.Perennial.net.url.urlStringF u = go!"http://" ++ u.Host' := by
  obtain ⟨hS, hO, hU, hF, hQ, hRP, hRF, hFQ, hOH, hP, hH, hc⟩ := h
  have he := escapeF_plainHost _ hc
  have e : _root_.Perennial.net.url.escapedPathF ("" : GoString) ("" : GoString) = [] := by decide +kernel
  have e0 : (("" : GoString)) = [] := by decide +kernel
  unfold _root_.Perennial.net.url.urlStringF
  rw [he, hS, hQ, hFQ, hP, hRP, e]
  simp [hH, e0]

theorem URLStringPlain.wp_proof [_root_.Perennial.net.url.Assumptions]
    (wp_String : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    URLStringPlain_spec (GF := GF) (hG := hG) := by
  intro p dq u h
  have e0 : (("" : GoString)) = [] := by decide +kernel
  rw [← urlStringF_plain u h]
  obtain ⟨hS, hO, hU, hF, hQ, hRP, hRF, hFQ, hOH, hP, hH, hc⟩ := h
  have hw := wp_String p dq u (by rw [hS]; decide) (hO.trans e0) hU hOH (hF.trans e0)
  iintro !>
  iapply hw

end proof

/-- **`url.URL.String`** of a URL of the scheme `http`, a host and a path (`URLString_spec`): `urlOf`, which is what
`URL.String.spec` says of such a URL (`urlStringF_http`). Until 2026-12-28 an axiom over an opaque `urlOf`. -/
theorem URLString.wp_proof [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [_root_.Perennial.net.url.Assumptions]
    (wp_String : _root_.Perennial.net.url.URL.String.spec (GF := GF) (hG := hG)) :
    URLString_spec (GF := GF) (hG := hG) := by
  intro p dq u hs ho hu hf hq hr _ hfq hoh
  have he : stringToGoString "" = [] := by simp [stringToGoString]
  rw [he] at ho hf hq hr
  have hres : urlOf u.Host' u.Path' = _root_.Perennial.net.url.urlStringF u :=
    (_root_.Perennial.net.url.urlStringF_http u hs hr hq hfq).symm
  rw [hres]
  have h := wp_String p dq u (by rw [hs]; decide) ho hu hoh hf
  iintro !>
  iapply h

end http
end EtcdGrove
end Perennial
