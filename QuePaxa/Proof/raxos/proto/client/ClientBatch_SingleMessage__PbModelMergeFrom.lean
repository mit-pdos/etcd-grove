/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch_SingleMessage__PbModelMergeFrom.lean`: the source's
frozen string copied if non-empty, its frozen unknown fields appended if any (as `KeyValue`'s,
`Proof/go_etcd_io/etcd/api/v3/mvccpb/KeyValue__PbModelMergeFrom.lean`).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelMergeFrom
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

set_option goose.wp.extras true

set_option maxHeartbeats 4000000 in
theorem raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.wp_proof :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelMergeFrom.spec (GF := GF) (hG := hG) := by
  intro p q s t
  wp_start as ⟨Hst, Hro⟩
  iunfold cbSingleDecSt at Hst
  icases Hst with ⟨%v, Hl, %Hs, Hu, Hucap⟩
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  iunfold cbSingleRoC at Hro
  icases Hro with ⟨%Hqnn, #HM, #Hpb⟩
  iunfold cbSingleHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hul := ownSlice_len _ _ _ $$ HUs
  (try wp_auto)
  wp_if_destruct
  · exfalso; exact Hlnn rfl
  simp only [decide_eq_false Hqnn]
  (try wp_auto)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl
  rcases t with ⟨str, u⟩
  simp only at Hul Hsl ⊢
  wp_if_destruct
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals first
    | (wp_apply wp_slice_append $$ [$Hu $Hucap $HUs] as %u' ⟨Hu, Hucap, -⟩)
    | (have hu0 : u = [] := by
         apply List.eq_nil_of_length_eq_zero; rw [Hul.1]; word
       subst hu0)
  all_goals
    (try wp_auto)
    iapply HΦ
    unfold cbSingleDecSt cbSingleMergeC
    iexists _
    iframe Hl
    simp only [List.append_nil]
    first
      | (have hne : ¬ str = [] := by
           have : str.length ≠ 0 := by have := ‹sint.Z (W64 0) < sint.Z (W64 ↑str.length)›; word
           intro h; rw [h] at this; exact this rfl
         simp only [hne, ite_false])
      | (have he : str = [] := by
           have : str.length = 0 := by have := ‹¬sint.Z (W64 0) < sint.Z (W64 ↑str.length)›; word
           exact List.eq_nil_of_length_eq_zero this
         simp only [he, ite_true])
    iframe
    ipureintro
    simp_all

end proof

end Perennial
