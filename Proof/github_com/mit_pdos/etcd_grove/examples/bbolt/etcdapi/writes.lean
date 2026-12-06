/-
Lean-first (no Rocq counterpart).

The proof of `writes`: the four comparisons, each against `writesA`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.writes

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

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

theorem writes.wp_proof : writes.spec (GF := GF) (hG := hG) := by
  intro k
  wp_start
  wp_auto
  repeat' wp_if_destruct
  all_goals (try wp_auto)
  all_goals (
    simp_all only [writesA, kPut, kDelete, kCreateBucket, kDeleteBucket,
      or_self, or_true, true_or, decide_true, decide_false]
    iapply HΦ; itrivial)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
