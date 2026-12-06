/-
Lean-first (no Rocq counterpart).

The proof of `enc.op`: the kind, then `Bucket`, `Key`, `Val`, `End`, `Limit`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__op
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__u64
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.enc__str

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

theorem enc.op.wp_proof (wp_byte1 : enc.byte1.spec (GF := GF) (hG := hG))
    (wp_str : enc.str.spec (GF := GF) (hG := hG)) (wp_u64 : enc.u64.spec (GF := GF) (hG := hG)) :
    enc.op.spec (GF := GF) (hG := hG) := by
  intro e bs o
  wp_start as He
  wp_auto
  wp_apply wp_byte1 $$ [$He] as He
  wp_apply wp_str $$ [$He] as He
  wp_apply wp_str $$ [$He] as He
  wp_apply wp_str $$ [$He] as He
  wp_apply wp_str $$ [$He] as He
  wp_apply wp_u64 $$ [$He] as He
  iapply HΦ
  simp only [encOp, List.append_assoc]
  iexact He

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
