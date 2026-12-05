/-
Proof of `Spec/google_golang_org/grpc/decodeBinHeaderE.lean` (#81 stage A7): as `decodeBinHeader.lean`,
keeping the decoders' `fmtErrorOkOrNil` of the error (base64's package fact).
-/
module

public import Spec.google_golang_org.grpc.decodeBinHeaderE
public import Proof.encoding.base64.Lemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.decodeBinHeaderE.wp_proof : grpc.decodeBinHeaderE.spec (GF := GF) (hG := hG) := by
  intro v
  wp_start as #Hpkg
  ihave #Hb : isPkgInit (PROP := IProp GF) pkg_id.encoding.base64 $$ []
  · iPkgInit
  unfold grpcHdr.binHdrDec
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  try wp_auto
  have hsr : BitVec.srem (W64 (v.length : Int)) (W64 4) = W64 (v.length : Int) % W64 4 :=
    base64.srem_nn _ _ (base64.msb_small _ (by word)) (by decide)
  have hmod : (W64 (v.length : Int) % W64 4).toNat = v.length % 4 := by
    rw [BitVec.toNat_umod]
    have : (W64 (v.length : Int)).toNat = v.length := by word
    rw [this]; rfl
  wp_if_destruct
  · have hm : v.length % 4 = 0 := by
      rw [hsr] at Hif
      have := congrArg BitVec.toNat Hif
      rw [hmod] at this
      exact this
    ihave ⟨%e, #He, #Hdec⟩ := encoding.base64.stdDecBInit_access $$ Hb
    wp_auto
    wp_apply Hdec as %b %err %bs Hbs %h #Hfe
    rw [if_pos hm]
    iapply HΦ
    iexists bs; iframe Hbs Hfe; ipureintro; exact h
  · have hm : ¬ v.length % 4 = 0 := by
      intro h; apply Hif; rw [hsr]; apply BitVec.eq_of_toNat_eq; rw [hmod, h]; rfl
    ihave ⟨%e, #He, #Hdec⟩ := encoding.base64.rawStdDecInit_access $$ Hb
    wp_auto
    wp_apply Hdec as %b %err %bs Hbs %h #Hfe
    rw [if_neg hm]
    iapply HΦ
    iexists bs; iframe Hbs Hfe; ipureintro; exact h

end proof

end EtcdGrove
end Perennial
