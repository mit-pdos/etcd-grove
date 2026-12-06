/-
Lean-first (no Rocq counterpart).

The proof of `audit`: `oneShot` of a view of one `opHash`, until its outcome is known; then its
result is the dump of the state its read event read (`knownEvP`), and `stateOf` gives that state back
(`stateOfA_dumpA`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.audit
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.oneShot
public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.stateOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WireLemmas
public import Net.Proof.net.Base
public import Proof.SliceLit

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

private theorem hashOp_opOk : opOk false hashOp := by
  unfold opOk opFits
  simp (config := { decide := true }) [hashOp, writesA, kHash, kSnapshot, kPut, kDelete, kCreateBucket,
    kDeleteBucket]

theorem audit.wp_proof (wp_oneShot : oneShot.spec (GF := GF) (hG := hG))
    (wp_stateOf : stateOf.spec (GF := GF) (hG := hG)) :
    audit.spec (GF := GF) (hG := hG) := by
  intro d h ρ q es0
  wp_start as ⟨#Ha, Hh, #Hd0⟩
  wp_auto
  wp_for
  wp_apply wp_slice_literal_exprs_ex (V := EOp)
  iintro -
  wp_auto
  iexists [_]
  isplitr
  · ipureintro; rfl
  iintro %slp - ⟨Hsl, Hsl_cap⟩
  wp_auto
  iapply fupd_wp
  imod (ownSlice_persist _ _ _) $$ Hsl with #Hsl
  imodintro
  wp_apply wp_oneShot d h ρ q es0 _ ⟨false, [hashOp], false⟩ (Or.inr ⟨Or.inl rfl, rfl, rfl⟩)
      (fun o ho => by rw [List.mem_singleton] at ho; rw [ho]; exact hashOp_opOk) $$ [$Ha $Hh $Hd0]
    as %y ⟨Hh, -, %out, #Hy, #Hk⟩
  · isplitr
    · iintro %hc; exact absurd hc.1 (by simp)
    unfold txnOwn hashOp
    iframe Hsl
    ipureintro; exact ⟨rfl, rfl⟩
  try wp_auto
  unfold outOwn
  icases Hy with ⟨%Hkn, #Hres⟩
  rw [Hkn]
  cases hk : out.known
  · try wp_auto
    wp_for_post
    iframe
  · ihave ⟨%tok, %es, %τ, #Hdur, -, %Hkp2⟩ := Hk $$ %rfl
    obtain ⟨⟨es1, Hrs, Hes⟩, Hpre⟩ := Hkp2
    simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte] at Hes
    subst Hes
    rw [runTxnA_hash] at Hrs
    unfold resultsOwn
    icases Hres with ⟨%xs, #Hxs, #Hrs⟩
    rw [Hrs]
    ihave %Hlen := BigSepL2.bigSepL2_length $$ Hrs
    obtain ⟨x0, rfl⟩ : ∃ x0, xs = [x0] := by
      match xs, Hlen with
      | [x0], _ => exact ⟨x0, rfl⟩
    icases BigSepL2.bigSepL2_singleton.1 $$ Hrs with Hr0
    unfold resOwn
    icases Hr0 with ⟨-, -, #Hdump⟩
    ihave %Hsll := ownSlice_len $$ Hxs
    try wp_auto
    have Hb' : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z y.Results'.len := by
      have := Hsll.1; simp at this; constructor <;> word
    simp only [Hb', _root_.and_self, ↓reduceIte]
    ihave Hel := ownSlice_elem_acc (V := EResult) (sint.Z (W64 0)) x0 y.Results' DFrac.discard [x0]
      (by decide) rfl $$ Hxs
    icases Hel with ⟨Hel, -⟩
    ihave Hx := resDump_acc _ x0 DFrac.discard $$ Hel
    icases Hx with ⟨Hd, -⟩
    try wp_auto
    wp_apply wp_stateOf x0.Dump' (dumpA (stEnd es1)) DFrac.discard $$ [$Hdump] as %l ⟨-, Hst⟩
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hh
    iexists es1 ++ [Ev.read tok τ]
    rw [stEnd_snoc_read]
    rw [stateOfA_dumpA]
    iframe Hst Hdur
    ipureintro; exact Hpre

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
