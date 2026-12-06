/-
Lean-first (no Rocq counterpart).

The proof of `bucket`: one letter of `buckets`, at a random index.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.bucket
public import Perennial.Spec.math.rand.Intn
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas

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

theorem bucket.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG)) :
    bucket.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Intn (W64 3) as %i %Hi
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  obtain ⟨hb, c, hc, hk⟩ := letter_slice [97#8, 98#8, 99#8] i ⟨Hi.1, by have h := Hi.2; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_eq h rfl⟩ (by decide)
  rw [ite_eq_left hb, hk]
  try wp_auto
  iapply HΦ
  ipureintro
  exact ⟨c, hc, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
