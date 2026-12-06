/-
Lean-first (no Rocq counterpart).

The proof of `sameResult`: field by field; the slices through `samePairs` and `sameDump`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameResult
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.samePairs
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.sameDump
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

theorem sameResult.wp_proof (wp_samePairs : samePairs.spec (GF := GF) (hG := hG))
    (wp_sameDump : sameDump.spec (GF := GF) (hG := hG)) :
    sameResult.spec (GF := GF) (hG := hG) := by
  intro a b ra rb dqa dqb
  wp_start as ⟨Ha, Hb⟩
  unfold resOwn
  icases Ha with ⟨%Hfa, Hpa, Hda⟩
  icases Hb with ⟨%Hfb, Hpb, Hdb⟩
  try wp_auto
  wp_if_destruct
  · have H1 := Hif; clear Hif
    try wp_auto
    wp_if_destruct
    · have H2 := Hif; clear Hif
      try wp_auto
      wp_if_destruct
      · have H3 := Hif; clear Hif
        wp_apply wp_samePairs $$ [$Hpa $Hpb] as %r1 ⟨Hpa, Hpb, %Hr1⟩
        wp_if_destruct
        · iapply HΦ
          iframe
          ipureintro
          refine ⟨Hfa, Hfb, ?_⟩
          rw [decide_eq_false (fun h => by subst h; simp at Hr1)]
        · wp_apply wp_sameDump $$ [$Hda $Hdb] as %r2 ⟨Hda, Hdb, %Hr2⟩
          try wp_auto
          iapply HΦ
          iframe
          ipureintro
          refine ⟨Hfa, Hfb, ?_⟩
          rw [Hr2]
          have Hp : ra.pairs = rb.pairs := of_decide_eq_true Hr1.symm
          apply decide_eq_decide.2
          rw [resA_eq_iff, ← Hfa.1, ← Hfb.1, ← Hfa.2.1, ← Hfb.2.1, ← Hfa.2.2, ← Hfb.2.2, H1, H2, H3, Hp]
          simp
      · iapply HΦ
        iframe
        ipureintro
        refine ⟨Hfa, Hfb, ?_⟩
        rw [decide_eq_false (fun h => Hif (by rw [Hfa.2.2, Hfb.2.2, h]))]
    · iapply HΦ
      iframe
      ipureintro
      refine ⟨Hfa, Hfb, ?_⟩
      rw [decide_eq_false (fun h => Hif (by rw [Hfa.2.1, Hfb.2.1, h]))]
  · iapply HΦ
    iframe
    ipureintro
    refine ⟨Hfa, Hfb, ?_⟩
    rw [decide_eq_false (fun h => Hif (by rw [Hfa.1, Hfb.1, h]))]

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
