/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/checkBindURLs.lean`: each URL passes the tests. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.checkBindURLs
public import Net.Spec.net.SplitHostPort
public import Spec.net.ParseIP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.checkBindURLs.wp_proof
    (hSplit : _root_.Perennial.net.SplitHostPort.spec (GF := GF) (hG := hG))
    (hParseIP : _root_.Perennial.net.ParseIP.spec (GF := GF) (hG := hG)) :
    embed.checkBindURLs.spec (GF := GF) (hG := hG) := by
  intro sl dqu us Hok
  wp_start as Hus
  ihave %Hul := ownSlice_len _ _ _ $$ Hus
  wp_auto
  ihave HF : (∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "Hus" ∷ sl ↦*{dqu} us ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k⌝ : IProp GF)
    $$ [i Hus]
  · iexists W64 0; iframe; ipureintro; decide
  wp_for HF
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem us (sint.nat k) as u
    wp_apply (wp_load_slice_index sl (sint.Z k) us dqu u Hk) $$ [Hus] as Hus
    · iframe; ipureintro; exact Hu_lookup
    obtain ⟨⟨hs, -⟩, h, pt, hh, hne, hfree⟩ := Hok u (List.mem_of_getElem? Hu_lookup)
    have hs1 : ¬ u.Scheme' = go!"unix" := by rw [hs]; decide
    have hs2 : ¬ u.Scheme' = go!"unixs" := by rw [hs]; decide
    rw [decide_eq_false hs1]
    wp_auto
    rw [decide_eq_false hs2]
    wp_auto
    rw [hh]
    wp_apply hSplit h pt hfree
    rw [decide_eq_false (embed.ipv4Host_ne_localhost hne)]
    wp_auto
    wp_apply hParseIP h hne $$ [$Hpkg] as %ip %b ⟨-, %hip, -⟩
    rw [decide_eq_false hip]
    wp_auto
    wp_for_post
    iframe
    iexists k + W64 1
    iframe
    ipureintro
    word
  · iapply HΦ
    iexact Hus

end proof

end EtcdGrove
end Perennial
