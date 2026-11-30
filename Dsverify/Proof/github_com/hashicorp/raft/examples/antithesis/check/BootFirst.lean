/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `BootFirst`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.BootFirst
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__firstIndex
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

set_option goose.wp.extras false in
theorem BootFirst.wp_proof
    (wp_has : Event.has.spec (GF := GF) (hG := hG))
    (wp_si : Event.firstIndex.spec (GF := GF) (hG := hG)) :
    BootFirst.spec (GF := GF) (hG := hG) := by
  intro e ev x
  wp_start as ⟨#He, %Hx⟩
  unfold bootFirst at Hx
  wp_auto
  wp_apply wp_has e ev (W32 512) $$ [He]
  · iexact He
  rw [show uint.nat (W32 512) = fFirstIndex from rfl]
  cases Hif : ev.has_ fFirstIndex
  · rw [if_neg (by simp [Hif])] at Hx
    cases Hx
    wp_auto
    iapply HΦ; ipureintro; rfl
  · rw [if_pos Hif] at Hx
    wp_auto
    wp_apply wp_si e ev x $$ [He] as %w %Hw
    · iframe He; ipureintro; exact Hx
    iapply HΦ; ipureintro; exact Hw

end proof

end HraftCheck
end EtcdGrove
end Perennial
