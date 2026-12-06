/-
Lean-first (no Rocq counterpart).

The proof of `randomOneShot`: the loop appends `randomOp`'s operations (each `opOk`, `genOp_opOk`),
then `oneShot` runs the transaction, its operations read-only for good.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.randomOp
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.oneShot
public import Perennial.Spec.math.rand.Intn
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Net.Proof.net.Base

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
open Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : Net.NetProtoGS] [σ : Net.NetSlotGS]

theorem randomOneShot.wp_proof (wp_Intn : math.rand.Intn.spec (GF := GF) (hG := hG))
    (wp_randomOp : randomOp.spec (GF := GF) (hG := hG))
    (wp_oneShot : oneShot.spec (GF := GF) (hG := hG)) :
    randomOneShot.spec (GF := GF) (hG := hG) := by
  intro d h ρ q w c how Hhow
  wp_start as ⟨#Ha, Hh⟩
  ihave #Hr : (isPkgInit (PROP := IProp GF) pkg_id.math.rand) $$ []
  · iPkgInit
  wp_auto
  ihave HI : (∃ (sl : GoSlice) (ops : List EOp),
      "txn" ∷ txn_ptr ↦ Txn.mk w sl c how ∗ "Hsl" ∷ sl ↦* ops ∗
      "Hcap" ∷ ownSliceCap EOp sl (DFrac.own 1) ∗ "%Hops" ∷ ⌜∀ o ∈ ops, opOk w o⌝ : IProp GF) $$ [txn]
  · iexists slice.nil, []
    iframe
    isplitl; · iapply ownSlice_nil
    isplitl; · iapply ownSliceCap_nil
    ipureintro; simp
  wp_for HI
  wp_apply wp_Intn (W64 4) as %i %Hi
  · (try iframe Hr); ipureintro; decide
  try wp_auto
  wp_if_destruct
  · wp_apply wp_randomOp w as %o %Ho
    try wp_auto
    wp_apply wp_slice_literal (V := EOp) [o]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl2] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    wp_for_post
    iframe
    iexists sl', ops ++ [o]
    iframe
    ipureintro
    intro o' ho'
    rcases List.mem_append.1 ho' with h1 | h1
    · exact Hops o' h1
    · rw [List.mem_singleton] at h1; rw [h1]; exact genOp_opOk w o Ho
  · have hb : (!decide (i = W64 0)) = false := by
      cases hh : (!decide (i = W64 0))
      · rfl
      · rw [hh] at Hif; exact absurd rfl Hif
    rw [hb, ite_eq_left (by simp)]
    try wp_auto
    iapply fupd_wp
    imod (ownSlice_persist _ _ _) $$ Hsl with #Hsl
    ihave Hd0 := monoListLbOwn_nil (GF := GF) (A := Ev) eg.dur
    imod Hd0 with #Hd0
    imodintro
    unfold histOwn
    icases Hh with ⟨Hh, Hhc⟩
    by_cases hwc : w = true ∧ c = true
    · wp_apply wp_oneShot d h ρ q [] (Txn.mk w sl c how) ⟨w, ops, c⟩ Hhow Hops $$ [$Ha $Hh Hhc]
        as %y ⟨Hh, Hhc, -⟩
      · isplitl [Hhc]
        · iintro %_; iexact Hhc
        unfold evDur
        iframe Hd0
        unfold txnOwn
        iframe Hsl
        ipureintro; exact ⟨rfl, rfl⟩
      try wp_auto
      iapply HΦ
      ihave Hhc := Hhc $$ %hwc
      iframe Hh Hhc
    · wp_apply wp_oneShot d h ρ q [] (Txn.mk w sl c how) ⟨w, ops, c⟩ Hhow Hops $$ [$Ha $Hh]
        as %y ⟨Hh, -, -⟩
      · isplitr
        · iintro %hc; exact absurd hc hwc
        unfold evDur
        iframe Hd0
        unfold txnOwn
        iframe Hsl
        ipureintro; exact ⟨rfl, rfl⟩
      try wp_auto
      iapply HΦ
      iframe Hh Hhc

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
