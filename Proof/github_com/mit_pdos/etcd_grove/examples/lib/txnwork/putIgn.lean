/-
Lean-first (no Rocq counterpart).

The proof of `putIgn`: with `IgnValue`, `put` of the old value (`lookup`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.putIgn
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.lookup
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.put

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

theorem putIgn.wp_proof (wp_lookup : lookup.spec (GF := GF) (hG := hG))
    (wp_put : put.spec (GF := GF) (hG := hG)) : putIgn.spec (GF := GF) (hG := hG) := by
  intro sl es dq r k v ign
  wp_start as ⟨Hs, %Hsort, %Hb⟩
  wp_auto
  wp_if_destruct
  · wp_apply wp_put sl es dq r k v $$ [$Hs] as %out ⟨Hs, Ho, Hocap⟩
    · ipureintro; exact ⟨Hsort, Hb⟩
    iapply HΦ
    rw [show putIgnL es r k v ign = putL es r k v by
      simp only [putIgnL]; rw [if_neg (fun h => h Hif)]]
    iframe
  · wp_apply wp_lookup sl es dq k $$ [$Hs] as %old %ok ⟨Hs, %Hlk⟩
    · ipureintro; exact Hsort
    wp_apply wp_put sl es dq r k old.Val' $$ [$Hs] as %out ⟨Hs, Ho, Hocap⟩
    · ipureintro; exact ⟨Hsort, Hb⟩
    iapply HΦ
    rw [show putIgnL es r k v ign = putL es r k old.Val' by
      simp only [putIgnL]; rw [if_pos Hif, ← Hlk]]
    iframe

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
