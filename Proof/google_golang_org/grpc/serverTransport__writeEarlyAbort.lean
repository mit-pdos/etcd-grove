/-
Proof of `Spec/google_golang_org/grpc/serverTransport__writeEarlyAbort.lean` over the model's body (#81
stage A3): the four fields' values (`strconv.Itoa`, `grpcutil.ContentType`, `Status.Code`/`Message`,
`encodeGrpcMessage`), their slice literal, `RawStatusProto`'s and `GetDetails`' bodies read through
`srvStatusNoDetails` (no details: no `grpc-status-details-bin`), and `writeHeaderBlock`.
-/
module

public import Spec.google_golang_org.grpc.serverTransport__writeEarlyAbort
public import Spec.google_golang_org.grpc.serverTransport__writeHeaderBlock
public import Spec.google_golang_org.grpc.internal.grpcutil.ContentType
public import Spec.google_golang_org.grpc.encodeGrpcMessage
public import Spec.google_golang_org.grpc.status.Status__Code
public import Spec.google_golang_org.grpc.status.Status__Message
public import Spec.strconv.Itoa

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.serverTransport.writeEarlyAbort.wp_proof
    (wp_writeHeaderBlock : grpc.serverTransport.writeHeaderBlock.spec (GF := GF) (hG := hG))
    (wp_ContentType : grpcutil.ContentType.spec (GF := GF) (hG := hG))
    (wp_encodeGrpcMessage : grpc.encodeGrpcMessage.spec (GF := GF) (hG := hG))
    (wp_Code : status.Status.Code.spec (GF := GF) (hG := hG))
    (wp_Message : status.Status.Message.spec (GF := GF) (hG := hG))
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG)) :
    grpc.serverTransport.writeEarlyAbort.spec (GF := GF) (hG := hG) := by
  intro t Svc Ps sc γ csub st c m http Q
  wp_start as ⟨#Ht, #Hsta, #Hnd, Hupd⟩
  (try wp_auto)
  wp_apply wp_Itoa as %hstr %Hhstr
  wp_apply wp_ContentType
  (try wp_auto)
  wp_apply (wp_Code st c m) $$ []
  · iexact Hsta
  (try wp_auto)
  wp_apply wp_Itoa as %cstr %Hcstr
  wp_apply (wp_Message st c m) $$ []
  · iexact Hsta
  (try wp_auto)
  wp_apply wp_encodeGrpcMessage
  (try wp_auto)
  wp_bind (App (Val (GoInstruction (CompositeLiteral
    (go.GoType.SliceType google_golang_org.grpc.headerField.ty)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := google_golang_org.grpc.headerField)
    (t := google_golang_org.grpc.headerField.ty)
    [{ Name' := go!":status", Value' := hstr },
     { Name' := go!"content-type", Value' := grpcHdr.contentTypeOf csub },
     { Name' := go!"grpc-status", Value' := cstr },
     { Name' := go!"grpc-message", Value' := grpcHdr.grpcMsgEnc m }]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %hsl ⟨Hhf, -⟩
  (try wp_auto)
  -- `RawStatusProto(st).GetDetails()`: the premise's empty details
  iunfold srvStatusNoDetails at Hnd
  icases Hnd with ⟨%p, %d, #Hsp, %hp, #Hpd, #Hdd⟩
  ihave %Hstn := status.statusAt_nonnull st c m $$ Hsta
  ihave %Hdl := ownSlice_len _ _ _ $$ Hdd
  (try wp_auto)
  wp_func_call
  wp_call
  (try wp_auto)
  rw [decide_eq_false Hstn]
  (try wp_auto)
  rw [method_unfold (v := #p)]
  (try wp_auto)
  rw [decide_eq_false hp]
  (try wp_auto)
  rw [decide_eq_false (show ¬ (sint.Z (W64 0) < sint.Z d.len) by
    obtain ⟨h1, h2⟩ := Hdl; simp only [List.length_nil] at h1; word)]
  (try wp_auto)
  simp only [google_golang_org.grpc.frameTrailer]
  rw [show (W8 6 : w8) = frameTrailer from rfl]
  wp_apply (wp_writeHeaderBlock t Svc Ps sc γ frameTrailer _ (srvAbortFields http csub c m)
      (DFrac.own 1) Q (Or.inr rfl)) $$ [Hhf Hupd] as %err ⟨Hhf, Hf, %Herr⟩
  · iframe #
    isplitl [Hhf]
    · subst Hhstr Hcstr
      unfold srvAbortFields srvCodeStr
      iexact Hhf
    iunfold srvBlockUpd at Hupd
    iexact Hupd
  (try wp_auto)
  iapply HΦ
  iexact Hf

end proof

end EtcdGrove
end Perennial
