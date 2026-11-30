/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `Comparable`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Comparable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.IsPrefix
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
theorem Comparable.wp_proof
    (wp_ip : IsPrefix.spec (GF := GF) (hG := hG)) :
    Comparable.spec (GF := GF) (hG := hG) := by
  intro al a bl b r
  wp_start as ⟨#Ha, #Hb, %Hr⟩
  unfold comparable orM at Hr
  cases h1 : isPrefix a b with
  | error _ => rw [h1] at Hr; cases Hr
  | ok x =>
  rw [h1] at Hr
  wpx
  wp_apply wp_ip al a bl b x $$ [Ha Hb]
  · iframe Ha Hb; ipureintro; exact h1
  cases x
  · simp at Hr
    wpx
    wp_apply wp_ip bl b al a r $$ [Ha Hb]
    · iframe Ha Hb; ipureintro; exact Hr
    wpx
    iapply HΦ; iempintro
  · simp at Hr
    subst Hr
    wpx
    iapply HΦ; iempintro

end proof

end HraftCheck
end EtcdGrove
end Perennial
