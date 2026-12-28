/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/resolveURL.lean`: the two tests of the scheme. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.resolveURL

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

theorem embed.resolveURL.wp_proof :
    embed.resolveURL.spec (GF := GF) (hG := hG) := by
  intro u
  wp_start
  wp_auto
  by_cases h1 : u.Scheme' = go!"unix"
  · have hd : ¬ (u.Scheme' = go!"https" ∨ u.Scheme' = go!"unixs") := by rw [h1]; decide
    obtain ⟨h3, h2⟩ := not_or.1 hd
    rw [if_pos (.inl h1), if_pos (.inl h1), decide_eq_false hd, decide_eq_true h1]
    wp_auto
    rw [decide_eq_false h3]
    wp_auto
    rw [decide_eq_false h2]
    iapply HΦ; itrivial
  rw [decide_eq_false h1]
  wp_auto
  by_cases h2 : u.Scheme' = go!"unixs"
  · have h3 : ¬ u.Scheme' = go!"https" := by rw [h2]; decide
    rw [if_pos (.inr h2), if_pos (.inr h2), decide_eq_true (Or.inr h2), decide_eq_true h2]
    wp_auto
    rw [decide_eq_false h3]
    wp_auto
    rw [decide_eq_true h2]
    iapply HΦ; itrivial
  rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg (not_or.2 ⟨h1, h2⟩), decide_eq_false h2]
  wp_auto
  by_cases h3 : u.Scheme' = go!"https"
  · rw [decide_eq_true h3, decide_eq_true (Or.inl h3)]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_eq_false h3, decide_eq_false (not_or.2 ⟨h3, h2⟩)]
  wp_auto
  rw [decide_eq_false h2]
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
