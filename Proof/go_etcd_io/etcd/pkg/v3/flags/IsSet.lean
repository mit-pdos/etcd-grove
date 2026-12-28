/-
`IsSet` (see its spec).
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.flags.IsSet
public import Proof.flag.LookupReg
public import Spec.flag.FlagSet__Visit

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode map

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Assumptions]

theorem flags.IsSet.wp_proof
    (wp_Visit : flag.FlagSet.Visit.spec (GF := GF) (hG := hG)) :
    flags.IsSet.spec (GF := GF) (hG := hG) := by
  intro f st name hb
  wp_start as Hf
  ihave %hwf := flag.ownFlagSet_wf f st $$ Hf
  wp_auto
  wp_apply wp_Visit f st _ (fun done => iprop(∃ b : Bool, flag.ownFlagSet f st ∗ name_ptr ↦ name ∗ set_ptr ↦ b ∗
      ⌜b = true ↔ name ∈ done.map (·.Name')⌝)) hb $$ [Hf name set] as %fls ⟨%hord, %b, Hf, name, set, %hb'⟩
  · iframe Hf
    isplitl
    · iintro Hf
      iexists false
      iframe
      ipureintro; simp
    · iintro !> %done %rest %fl %l %hord #Hl !> %Φ' ⟨%b, Hf, name, set, %hb'⟩ HΦ'
      wp_auto
      iunfold flag.isFlagPtr at Hl
      iStructNamed Hl
      wp_auto
      wp_if_destruct
      · iapply HΦ'
        iexists true
        iframe
        ipureintro; simp
      · iapply HΦ'
        iexists b
        iframe
        ipureintro
        rw [hb', List.map_append, List.mem_append]
        simp [Ne.symm (by assumption)]
  have he : b = decide (name ∈ st.wasSet) := by
    rw [Bool.eq_iff_iff, hb', decide_eq_true_iff]
    constructor
    · intro h
      obtain ⟨fl, hfl, rfl⟩ := List.mem_map.1 h
      exact of_decide_eq_true (List.mem_filter.1 (hord.1.mem_iff.1 hfl)).2
    · intro h
      obtain ⟨fl, hfl, rfl⟩ := List.mem_map.1 (hwf.sets _ h)
      exact List.mem_map.2 ⟨fl, hord.1.mem_iff.2 (List.mem_filter.2 ⟨hfl, decide_eq_true h⟩), rfl⟩
  rw [he]
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
