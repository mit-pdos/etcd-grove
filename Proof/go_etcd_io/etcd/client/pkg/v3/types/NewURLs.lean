/-
The trust boundary: `types.NewURLs` (goose `trusted`: it calls `strings.TrimSpace`, names only in Perennial, and
`net.SplitHostPort`, names only).

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque` body
(`TrustedCode/`, goose `trusted`): the axiom is `types.NewURLs.implOk`, of that body, with the witness
`types.NewURLs.implOk_witness` (the translated body of `netutil.stringsToURLs`, proved over `url.Parse`'s spec), and
`types.NewURLs.wp_proof` is a theorem from it.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Spec.net.url.Parse
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL
public import Code.go_etcd_io.etcd.pkg.v3.netutil

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `types.NewURLs.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/types/NewURLs.lean`) of a body `impl` in place of the
table entry. -/
abbrev types.NewURLs.implSpec (impl : val) : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (ss : List GoString),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types ∗ sl ↦*{dq} ss }}
    (App (Val impl) (Val #sl))
  {{ (us : GoSlice) (uvs : List _root_.Perennial.net.url.URL), RET (PairV #us #GoInterface.nil);
      sl ↦*{dq} ss ∗ us ↦* uvs ∗
      ⌜uvs.length = ss.length ∧ ∀ u ∈ uvs, ∃ s ∈ ss, types.parsedPeerURL s u⌝ }}

include sem in
/-- **Trust boundary** (rafthttp stage 6a): etcd's `NewURLs` (`client/pkg/types/urls.go:28` at the fork's pin) makes a
slice of `len(strs)` URLs (`len(strs) > 0`: no `"no valid URLs given"` error); for each string, `strings.TrimSpace`
(none here: no space), `url.Parse` (of `http://host:port`, host bytes letters, digits, `.`, `-`: no error, a URL with
scheme `http` and that host, its other fields empty, no user, `ForceQuery` and `OmitHost` false), the `host:port` check
(`net.SplitHostPort`: one `:`) and the no-path check pass, `all[i] = *u`; then it sorts the slice in place
(`URLs.Sort`) and returns it with no error.

(etcd-grove#94 batch S, 2026-12-16) Stated of the `opaque` body `go_etcd_io.etcd.client.pkg.v3.types.NewURLs.impl`
(`TrustedCode/`, goose `trusted`), to which the package's `Assumptions` pin the table entry; until then the axiom
`types.NewURLs.wp_proof` over the entry itself, which an instance could bind to another body. It takes the package's
`Assumptions` (premise only), as its witness does (`url.Parse`'s table entry, through `import_url_Assumption`). -/
axiom types.NewURLs.implOk [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.Assumptions] :
  types.NewURLs.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.NewURLs.impl

/-- **A witness of `types.NewURLs.implOk`**: the translated body of etcd's `netutil.stringsToURLs`
(`pkg/netutil/netutil.go:207`: `url.Parse` of each string, appended), proved over `url.Parse`'s spec (proved over the
translated `net/url`), has `types.NewURLs.implSpec` in every semantics instance, so interpreting the `opaque` as it
turns the axiom into this theorem. It produces the axiom's whole post: the URLs in order (`netutil.peerURLOf`, so
`types.parsedPeerURL` of their strings), as many as the strings. -/
theorem types.NewURLs.implOk_witness [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.types.Assumptions]
    (hParse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG)) :
    types.NewURLs.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.pkg.v3.netutil.stringsToURLs.impl := by
  intro sl dq ss _ hss
  wp_start_folded as Hs
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
  unfold _root_.Perennial.go_etcd_io.etcd.pkg.v3.netutil.stringsToURLs.impl
  wp_call
  ihave %Hsl := ownSlice_len _ _ _ $$ Hs
  wp_auto
  wp_apply (wp_slice_make3 (V := _root_.Perennial.net.url.URL) (W64 0) sl.len ⟨by decide, Hsl.2⟩)
    as %u0 ⟨Hu0, Hcap0, -⟩
  (try wp_auto)
  ihave HF : (∃ (k : w64) (sv : GoString) (usl : GoSlice),
      "i" ∷ i_ptr ↦ k ∗ "str" ∷ str_ptr ↦ sv ∗ "urls" ∷ urls_ptr ↦ usl ∗
      "Hu" ∷ usl ↦* (ss.take (sint.nat k)).map netutil.peerURLOf ∗
      "Hcap" ∷ ownSliceCap _root_.Perennial.net.url.URL usl (DFrac.own 1) ∗ "Hs" ∷ sl ↦*{dq} ss ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z sl.len⌝ : IProp GF)
    $$ [i str urls Hu0 Hcap0 Hs]
  · iexists W64 0, _, u0
    iframe
    ipureintro
    exact ⟨by decide, Hsl.2⟩
  wp_for HF
  obtain ⟨Hk1, Hk2⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem ss (sint.nat k) as s
    have hs : types.plainPeerURL s := hss s (List.mem_of_getElem? Hs_lookup)
    wp_apply (wp_load_slice_index sl (sint.Z k) ss dq s Hk1) $$ [Hs] as Hs
    · iframe; ipureintro; exact Hs_lookup
    (try wp_auto)
    wp_apply (hParse s (netutil.parseOk_plainPeer s hs)) as %u %err Hr
    rw [netutil.parseURL_plainPeer s hs]
    simp only [_root_.Perennial.net.url.userAt]
    icases Hr with ⟨%Herr, %ul, Hup, %Hul⟩
    subst Herr Hul
    (try wp_auto)
    wp_apply wp_slice_literal (V := _root_.Perennial.net.url.URL) [netutil.peerURLOf s]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hu $Hcap $Hsl1] as %sl' ⟨Hu, Hcap, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists k + W64 1, s, sl'
    iframe
    have hkn : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
    have htake : (ss.take (sint.nat k + 1)).map netutil.peerURLOf =
        (ss.take (sint.nat k)).map netutil.peerURLOf ++ [netutil.peerURLOf s] := by
      rw [List.take_add_one, Hs_lookup]; simp
    rw [hkn, htake]
    iframe
    ipureintro
    constructor <;> word
  · (try wp_auto)
    have hk : sint.nat k = ss.length := by rw [Hsl.1]; unfold sint.nat; word
    rw [hk, List.take_length]
    iapply HΦ
    iframe
    ipureintro
    refine ⟨List.length_map _, fun u hu => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hu
    exact ⟨s, hs, netutil.peerURLOf_parsed s (hss s hs)⟩

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

/-- `types.NewURLs.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem types.NewURLs.wp_proof : types.NewURLs.spec (GF := GF) (hG := hG) := by
  unfold types.NewURLs.spec
  simp only [func_unfold]
  exact types.NewURLs.implOk

end link

end EtcdGrove
end Perennial
