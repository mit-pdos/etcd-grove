/-
Lean-first (no Rocq counterpart).

The proof of `opCount`: the most of three lengths.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.opCount

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open Classical

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

theorem opCount.wp_proof : opCount.spec (GF := GF) (hG := hG) := by
  intro a b c n1 n2 n3
  wp_start as %H
  wp_auto
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  wp_if_destruct
  · wp_if_destruct
    · have heq : c.len = W64 (max (max (n1 : Int) n2) n3) := by word
      rw [← heq]; iapply HΦ; ipureintro; trivial
    · have heq : b.len = W64 (max (max (n1 : Int) n2) n3) := by word
      rw [← heq]; iapply HΦ; ipureintro; trivial
  · wp_if_destruct
    · have heq : c.len = W64 (max (max (n1 : Int) n2) n3) := by word
      rw [← heq]; iapply HΦ; ipureintro; trivial
    · have heq : a.len = W64 (max (max (n1 : Int) n2) n3) := by word
      rw [← heq]; iapply HΦ; ipureintro; trivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
