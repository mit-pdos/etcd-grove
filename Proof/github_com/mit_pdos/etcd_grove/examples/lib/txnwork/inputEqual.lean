/-
Lean-first (no Rocq counterpart).

The proof of `inputEqual`: `cmpInput` is `0` exactly on equal inputs (`LawfulEqCmp`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.inputEqual
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.cmpInput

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

theorem inputEqual.wp_proof (wp_cmpInput : cmpInput.spec (GF := GF) (hG := hG)) :
    inputEqual.spec (GF := GF) (hG := hG) := by
  intro a b am bm
  wp_start as ⟨#Ha, #Hb⟩
  wp_auto
  wp_apply wp_cmpInput a b am bm $$ [$Ha $Hb]
  have e : decide (ordW (cmpInO am bm) = W64 0) = decide (am = bm) := by
    apply decide_eq_decide.2
    rw [ordW_eq_zero]
    exact ⟨Std.LawfulEqCmp.eq_of_compare, fun h => h ▸ Std.ReflCmp.compare_self⟩
  rw [← e]
  iapply HΦ; itrivial

end proof

end etcd_txnlin
end EtcdGrove
end Perennial
