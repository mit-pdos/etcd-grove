/-
The proof of `Net/Spec/models_lab/pbcodec/AppendString.lean`: `AppendVarint(b, uint64(len(s)))`, then Go's
`append` of `[]byte(s)`.
-/
module

public import Net.Spec.models_lab.pbcodec.AppendString
public import Net.Spec.models_lab.pbcodec.AppendVarint
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace models_lab.pbcodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : models_lab.pbcodec.Assumptions]

set_option goose.wp.extras true

theorem AppendString.wp_proof (wp_AppendVarint : AppendVarint.spec (GF := GF) (hG := hG)) :
    AppendString.spec (GF := GF) (hG := hG) := by
  intro b bs s
  wp_start as ⟨Hb, Hcap⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hb
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hsl0
  (try wp_auto)
  wp_apply wp_AppendVarint $$ [$Hb $Hcap] as %b1 ⟨Hb1, Hcap1, Hk1⟩
  (try wp_auto)
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
  wp_apply EtcdGrove.wp_slice_append_keep $$ [$Hb1 $Hcap1 $Hsl] as %b' ⟨Hb', Hcap', Hv, Hk2⟩
  ihave Hk := EtcdGrove.sliceKeep_trans b b1 b' Hwf.1 $$ [$Hk1 $Hk2]
  (try wp_auto)
  iapply HΦ
  have hl : uint.nat (W64 (s.length : Int)) = s.length := by word
  simp only [EtcdGrove.Wire.FVal.payload]
  rw [hl, List.append_assoc]
  iframe

end proof

end models_lab.pbcodec
end Perennial
