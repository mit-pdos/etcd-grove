/-
Lean-first (no Rocq counterpart).

The proof of `key`: one letter of `keyLetters`, then, one time in two, a second.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.key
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

theorem key.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG)) :
    key.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Intn (W64 4) as %i %Hi
  · (try iframe Hr); ipureintro; decide
  obtain ⟨hb, c, hc, hk⟩ := letter_slice [97#8, 98#8, 99#8, 100#8] i ⟨Hi.1, by have h := Hi.2; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_eq h rfl⟩ (by decide)
  rw [ite_eq_left hb, hk]
  try wp_auto
  wp_apply wp_Intn (W64 2) as %b %Hb
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_Intn (W64 4) as %j %Hj
    · (try iframe Hr); ipureintro; decide
    try wp_auto
    obtain ⟨hb2, c2, hc2, hk2⟩ := letter_slice [97#8, 98#8, 99#8, 100#8] j ⟨Hj.1, by have h := Hj.2; simp only [List.length_cons, List.length_nil]; exact lt_of_lt_of_eq h rfl⟩ (by decide)
    rw [ite_eq_left hb2, hk2]
    try wp_auto
    iapply HΦ
    ipureintro
    refine ⟨Or.inr rfl, ?_⟩
    intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · try wp_auto
    iapply HΦ
    ipureintro
    refine ⟨Or.inl rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact hc

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
