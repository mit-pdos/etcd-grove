/-
Lean-first (no Rocq counterpart).

The proof of `forEach`: `Bucket.ForEach` with the visitor appending each entry, its invariant at the
`i`-th entry the slice `ps` of the first `i` entries of `bktEnts m`; the visitor never fails.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.forEach
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Spec.go_etcd_io.bbolt.Bucket__ForEach

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi
open bbolt (Data BktData BoltEnt bktEnts)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

theorem forEach.wp_proof
    (hFE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      bbolt.Bucket.ForEach.spec (GF := GF) (hG := hG)) :
    forEach.spec (GF := GF) (hG := hG) := by
  intro _ _ _ tx γ q T b n m
  wp_start as ⟨Htx, #Hb, %Hm⟩
  try wp_auto
  wp_apply (hFE tx γ q T b n m _
      (fun i => iprop(∃ (asl : GoSlice) (acc : List EPair), ps_ptr ↦ asl ∗ asl ↦* acc ∗
        ownSliceCap EPair asl (DFrac.own 1) ∗ ⌜acc.map entOf = (bktEnts m).take i⌝))
      (fun _ _ => iprop(False))) $$ [$Htx $Hb ps] as %err ⟨Htx, Hr⟩
  · isplitr; · ipureintro; exact Hm
    isplitl
    · iexists _, []
      iframe
      isplitl; · iapply ownSlice_nil
      isplitl; · iapply ownSliceCap_nil
      ipureintro; rfl
    iintro !> %i %k %v
    wp_start as ⟨%Hi, HI, #Hat, Htx⟩
    icases HI with ⟨%asl, %acc, Hps, Hacc, Hcap, %Hacc⟩
    obtain ⟨e, he⟩ : ∃ e, (bktEnts m)[i]? = some e := ⟨_, List.getElem?_eq_getElem Hi⟩
    unfold bbolt.curAt
    rw [he]
    icases Hat with ⟨%Hnn, #Hek, #Hev⟩
    try wp_auto
    wp_apply (wp_txStr tx γ q T k e.1) $$ [$Hek $Htx] as Htx
    wp_apply (wp_txStr tx γ q T v e.2) $$ [$Hev $Htx] as Htx
    try wp_auto
    wp_apply wp_slice_literal (V := EPair) [{ Key' := e.1, Val' := e.2 }]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_apply wp_slice_append $$ [$Hacc $Hcap $Hsl2] as %asl' ⟨Hacc, Hcap, -⟩
    try wp_auto
    iapply HΦ
    iframe
    ileft
    isplitr; · ipureintro; rfl
    iexists asl', acc ++ [{ Key' := e.1, Val' := e.2 }]
    iframe
    ipureintro
    rw [List.take_add_one, he, List.map_append, Hacc]
    rfl
  icases Hr with (⟨%Herr, HI⟩ | ⟨%j, -, Hf⟩)
  · icases HI with ⟨%asl, %acc, Hps, Hacc, Hcap, %Hacc⟩
    try wp_auto
    iapply HΦ
    iframe
    unfold pairsOwn
    iexists acc
    iframe
    ipureintro
    rw [Hacc, List.take_length]
  · iexfalso; iexact Hf

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
