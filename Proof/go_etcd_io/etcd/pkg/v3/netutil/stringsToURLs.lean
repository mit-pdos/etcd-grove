/-
The proof of `netutil.stringsToURLs(us)` (`pkg/netutil/netutil.go:207-217`) on plain peer URL strings: `url.Parse` of
each (`url.Parse.spec`, the strings parsed by `netutil.parseURL_plainPeer`), appended. Lean-first (m1-adv, 2026-12-11).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.netutil.stringsToURLs
public import Spec.net.url.Parse
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.ParsePeerURL

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.netutil.Assumptions]

theorem netutil.stringsToURLs.wp_proof
    (hParse : _root_.Perennial.net.url.Parse.spec (GF := GF) (hG := hG)) :
    netutil.stringsToURLs.spec (GF := GF) (hG := hG) := by
  intro sl dq ss hss
  wp_start as Hs
  ihave #Hurl : isPkgInit (PROP := IProp GF) pkg_id.net.url $$ []
  · iPkgInit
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

end proof

end EtcdGrove
end Perennial
