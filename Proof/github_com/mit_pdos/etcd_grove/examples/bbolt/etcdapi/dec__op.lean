/-
Lean-first (no Rocq counterpart).

The proof of `dec.op`: `byte1`, four `str`s, `u64`, each step's facts chained (`DecStep`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__op
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__byte1
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__str
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.dec__u64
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

theorem dec.op.wp_proof (wp_byte1 : dec.byte1.spec (GF := GF) (hG := hG))
    (wp_str : dec.str.spec (GF := GF) (hG := hG)) (wp_u64 : dec.u64.spec (GF := GF) (hG := hG)) :
    dec.op.spec (GF := GF) (hG := hG) := by
  intro d dq bs ok
  wp_start as Hd
  try wp_auto
  wp_apply wp_byte1 $$ [$Hd] as %k ⟨%r0, %ok0, Hd, %H0⟩
  try wp_auto
  wp_apply wp_str $$ [$Hd] as %s1 ⟨%r1, %ok1, Hd, %H1⟩
  try wp_auto
  wp_apply wp_str $$ [$Hd] as %s2 ⟨%r2, %ok2, Hd, %H2⟩
  try wp_auto
  wp_apply wp_str $$ [$Hd] as %s3 ⟨%r3, %ok3, Hd, %H3⟩
  try wp_auto
  wp_apply wp_str $$ [$Hd] as %s4 ⟨%r4, %ok4, Hd, %H4⟩
  try wp_auto
  wp_apply wp_u64 $$ [$Hd] as %l ⟨%r5, %ok5, Hd, %H5⟩
  try wp_auto
  iapply HΦ
  iexists r5, ok5
  iframe
  ipureintro
  obtain ⟨S0, O0, D0⟩ := byte1_step H0
  obtain ⟨S1, O1, D1⟩ := H1
  obtain ⟨S2, O2, D2⟩ := H2
  obtain ⟨S3, O3, D3⟩ := H3
  obtain ⟨S4, O4, D4⟩ := H4
  obtain ⟨S5, O5, D5⟩ := u64_step H5
  refine ⟨S5.trans (S4.trans (S3.trans (S2.trans (S1.trans S0)))),
    fun h => O0 (O1 (O2 (O3 (O4 (O5 h))))), fun y rest h => ?_⟩
  simp only [encOp, List.append_assoc] at h
  obtain ⟨rfl, rfl, rfl⟩ := D0 _ _ h
  obtain ⟨rfl, rfl, rfl⟩ := D1 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D2 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D3 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D4 _ _ rfl
  obtain ⟨rfl, rfl, rfl⟩ := D5 _ _ rfl
  exact ⟨rfl, rfl, rfl⟩

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
