/-
The proof of `Spec/google_golang_org/grpc/status/NewNoDetails.lean`, over grpc's translated `status.New`
and `internal/status.New` (as `status.wp_internal_New`, keeping the empty `Details`).
-/
module

public import Spec.google_golang_org.grpc.status.NewNoDetails
public import Proof.google_golang_org.grpc.internal.status.Methods

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]
variable [istatus_sem : google_golang_org.grpc.internal.status.Assumptions]

/-- `status.New(c, msg)` is `internal/status.New(c, msg)`, `&Status{s: &spb.Status{Code: int32(c),
Message: msg}}`: its `Details` is the zero value, `nil`. -/
theorem status.NewNoDetails.wp_proof : status.NewNoDetails.spec (GF := GF) (hG := hG) := by
  intro c msg
  wp_start
  wp_auto
  wp_func_call
  wp_call
  iapply wp_fupd
  wp_auto
  ihave %hp := typedPointsto_not_null _ _ _ $$ «$v0»
  ihave %hs := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$v0»
  iStructNamed «$r0»
  ipersist Code
  ipersist Message
  ipersist unknownFields
  ipersist Details
  ipersist s
  ihave #Hu : (slice.nil ↦*□ ([] : List w8)) $$ []
  · iapply ownSlice_nil
  ihave #Hd : (slice.nil ↦*□ ([] : List Loc)) $$ []
  · iapply ownSlice_nil
  imodintro
  iapply HΦ
  isplitl []
  · unfold status.statusAt status.statusAtRaw
    isplitr
    · ipureintro; exact hs
    imodintro
    iexists _
    iframe s Code Message
    isplitr
    · ipureintro; exact hp
    iexists _, _, [], []
    iframe unknownFields Details Hu Hd
    isplitr
    · ipureintro; exact ufWire_nil _
    iapply BigSepL.bigSepL_nil.2; iempintro
  unfold srvStatusNoDetails
  iexists _, _
  iframe s Details Hd
  ipureintro; exact hp

end proof

end EtcdGrove
end Perennial
