/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch_SingleMessage__PbModelAppend.lean`: a non-empty
string's tag and its bytes (`AppendTag`, `AppendString`), its UTF-8 check (`ValidString`: valid), then the
unknown fields (frozen beside the invariant, `pbMsg`).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch_SingleMessage__PbModelAppend
public import Net.Spec.models_lab.pbcodec.AppendTag
public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.ValidString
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
variable [models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem cbSingleEnc_unfold (s : CbSingleC) :
    cbSingleEnc s = (if s.str = [] then [] else Wire.tag 1 2 ++ Wire.FVal.payload (.len s.str)) ++ s.uf := by
  unfold cbSingleEnc fStr
  split
  · rfl
  · simp [fBytes, Wire.FVal.payload, tag_eq_wire, varint_eq_varintEnc]

set_option maxHeartbeats 1000000 in
theorem raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.wp_proof
    (wp_AppendTag : models_lab.pbcodec.AppendTag.spec (GF := GF) (hG := hG))
    (wp_AppendString : models_lab.pbcodec.AppendString.spec (GF := GF) (hG := hG))
    (wp_ValidString : models_lab.pbcodec.ValidString.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch_SingleMessage.PbModelAppend.spec (GF := GF) (hG := hG) := by
  intro p s b bs cached hv
  wp_start as ⟨Hm, Hb, Hcap⟩
  iunfold cbSingleRoC at Hm
  icases Hm with ⟨%Hl, #HM, #Hpb⟩
  iunfold cbSingleHidden at Hpb
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #HUs⟩, -⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  (try wp_auto)
  simp only [decide_eq_false Hl]
  (try wp_auto)
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl
  rw [cbSingleEnc_unfold]
  wp_if_destruct
  · have hne : s.str ≠ [] := by
      have : s.str.length ≠ 0 := by word
      intro h; rw [h] at this; exact this rfl
    simp only [hne, ite_false]
    (try wp_auto)
    wp_apply (wp_AppendTag _ _ _ _ (by decide) (by decide)) $$ [$Hb $Hcap] as %b1 ⟨Hb, Hcap, Hk1⟩
    (try wp_auto)
    wp_apply wp_AppendString $$ [$Hb $Hcap] as %b2 ⟨Hb, Hcap, Hk2⟩
    (try wp_auto)
    wp_apply wp_ValidString
    rw [hv]
    (try wp_auto)
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b3 ⟨Hb, Hcap, -, Hk3⟩
    (try wp_auto)
    ihave Hk := sliceKeep_trans b b1 b2 Hwf.1 $$ [$Hk1 $Hk2]
    ihave Hk := sliceKeep_trans b b2 b3 Hwf.1 $$ [$Hk $Hk3]
    iapply HΦ
    simp only [List.append_assoc]
    iframe
  · have he : s.str = [] := by
      have : s.str.length = 0 := by word
      exact List.eq_nil_of_length_eq_zero this
    simp only [he, ite_true, List.nil_append]
    (try wp_auto)
    wp_apply wp_slice_append_keep $$ [$Hb $Hcap $HUs] as %b3 ⟨Hb, Hcap, -, Hk3⟩
    (try wp_auto)
    iapply HΦ
    iframe

end proof

end Perennial
