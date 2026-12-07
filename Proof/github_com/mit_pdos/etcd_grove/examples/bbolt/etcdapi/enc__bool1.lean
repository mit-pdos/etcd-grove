/-
Lean-first (no Rocq counterpart).

The proof of `enc.bool1`: `byte1` of 1 or 0.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__bool1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem enc.bool1.wp_proof (wp_byte1 : enc.byte1.spec (GF := GF) (hG := hG)) :
    enc.bool1.spec (GF := GF) (hG := hG) := by
  intro e bs x
  wp_start as He
  wp_auto
  cases x
  · wp_auto
    wp_apply wp_byte1 $$ [$He] as He
    iapply HΦ
    simp only [encBool, encByte, Bool.false_eq_true, ↓reduceIte]
    iexact He
  · wp_auto
    wp_apply wp_byte1 $$ [$He] as He
    iapply HΦ
    simp only [encBool, encByte, Bool.false_eq_true, ↓reduceIte]
    iexact He

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
