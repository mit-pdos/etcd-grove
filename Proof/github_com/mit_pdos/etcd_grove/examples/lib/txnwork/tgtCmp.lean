/-
Lean-first (no Rocq counterpart).

The proof of `tgtCmp`: the target's comparison.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.tgtCmp
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpStr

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

theorem tgtCmp.wp_proof (wp_cmpInt : cmpInt.spec (GF := GF) (hG := hG))
    (wp_cmpStr : cmpStr.spec (GF := GF) (hG := hG)) : tgtCmp.spec (GF := GF) (hG := hG) := by
  intro a b t
  wp_start
  wp_auto
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show tgtCmpL a b (W64 1) = cmpW a.R'.Ver' b.R'.Ver' by simp [tgtCmpL]]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show tgtCmpL a b (W64 2) = cmpW a.R'.Create' b.R'.Create' by simp [tgtCmpL]]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpInt
    rw [show tgtCmpL a b (W64 3) = cmpW a.R'.Mod' b.R'.Mod' by simp [tgtCmpL]]
    iapply HΦ; itrivial
  wp_if_destruct
  · wp_apply wp_cmpStr
    rw [show tgtCmpL a b (W64 4) = cmpS a.R'.Val' b.R'.Val' by simp [tgtCmpL]]
    iapply HΦ; itrivial
  wp_apply wp_cmpStr
  rw [show tgtCmpL a b t = cmpS a.Key' b.Key' by simp only [tgtCmpL, *, if_false]]
  iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
