/-
Lean-first (no Rocq counterpart).

The proof of `rangeOf` (unfinished).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rangeOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.pairs
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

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

theorem rangeOf.wp_proof (wp_pairs : pairs.spec (GF := GF) (hG := hG)) :
    rangeOf.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
