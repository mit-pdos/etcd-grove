/-
Lean-first (no Rocq counterpart).

The proof of `apply` (unfinished).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.apply
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.writes
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dump
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyState
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.copyBucket
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.rangeOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.upTo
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

theorem apply.wp_proof (wp_writes : writes.spec (GF := GF) (hG := hG))
    (wp_dump : dump.spec (GF := GF) (hG := hG))
    (wp_copyState : copyState.spec (GF := GF) (hG := hG))
    (wp_copyBucket : copyBucket.spec (GF := GF) (hG := hG))
    (wp_rangeOf : rangeOf.spec (GF := GF) (hG := hG))
    (wp_upTo : upTo.spec (GF := GF) (hG := hG))
    (wp_pairs : pairs.spec (GF := GF) (hG := hG)) :
    apply.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
