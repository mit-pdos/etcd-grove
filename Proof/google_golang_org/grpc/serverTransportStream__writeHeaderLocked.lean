/-
Proof of `Spec/google_golang_org/grpc/serverTransportStream__writeHeaderLocked.lean` over the model's
body (#81 stage A11): the two header fields appended to a fresh slice, the `nil` header's fields
(none, `appendHeaderFieldsFromMD`), `writeHeaderBlock`; on its error, `closeStream` (canceled: `contextErr(context.Canceled)`); else, with a stats
handler (`srvTransIs`'s fact: `grpcStatsHandlerOk`), its `HandleRPC` triple on the `OutHeader` event,
persisted (`rpcEvIs`), whose header is the `nil` header's `Copy()`: an empty, read-only map.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__writeHeaderLocked
public import Spec.google_golang_org.grpc.internal.grpcutil.ContentType
public import Spec.google_golang_org.grpc.appendHeaderFieldsFromMD
public import Spec.google_golang_org.grpc.serverTransport__writeHeaderBlock
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.serverTransportStream__Context
public import Proof.google_golang_org.grpc.metadata.CopyPtr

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

set_option hygiene false in
/-- One `headerFields = append(headerFields, headerField{...})` (as `createHeaderFields`' proof). -/
local macro "append_hf" : tactic => `(tactic| (
  (try wp_auto)
  wp_bind (App (Val (GoInstruction (CompositeLiteral
    (go.SliceType google_golang_org.grpc.headerField.ty)))) (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := google_golang_org.grpc.headerField)
    (t := google_golang_org.grpc.headerField.ty) [_]
  wp_auto
  isplitl []
  · ipureintro; rfl
  iintro %lsl ⟨Hlsl, -⟩
  wp_apply wp_slice_append (V := google_golang_org.grpc.headerField) $$ [Hhf Hcap Hlsl]
    as %hsl ⟨Hhf, Hcap, -⟩
  · isplitl [Hhf]
    · iexact Hhf
    isplitl [Hcap]
    · iexact Hcap
    iexact Hlsl))

theorem grpc.serverTransportStream.writeHeaderLocked.wp_proof
    (wp_ContentType : grpcutil.ContentType.spec (GF := GF) (hG := hG))
    (wp_appendHeaderFieldsFromMD : grpc.appendHeaderFieldsFromMD.spec (GF := GF) (hG := hG))
    (wp_writeHeaderBlock : grpc.serverTransport.writeHeaderBlock.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.serverTransportStream.Context.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.writeHeaderLocked.spec (GF := GF) (hG := hG) := by
  intro s t Svc Ps sc γ csub ci cd dq dqh Q
  wp_start as ⟨#Hsh, Hst, #Ht, Hcs, Hsc, Hhd, Hctx, #Hci, #Hsok, Hupd⟩
  wp_auto
  wp_apply (wp_slice_make3 (V := google_golang_org.grpc.headerField)
    (t := google_golang_org.grpc.headerField.ty) (W64 0) (W64 2) (by word)) as %hf0 ⟨Hhf, Hcap, -⟩
  append_hf
  wp_apply wp_ContentType
  append_hf
  wp_apply wp_appendHeaderFieldsFromMD
  (try wp_auto)
  simp only [google_golang_org.grpc.frameHeader]
  rw [show (W8 5 : w8) = frameHeader from rfl]
  wp_apply (wp_writeHeaderBlock t Svc Ps sc γ frameHeader hsl (srvHdrFields csub) (DFrac.own 1) Q
      (Or.inl rfl)) $$ [Hhf Hupd] as %err ⟨Hhf, Hf, %Herr⟩
  · iframe #
    isplitl [Hhf]
    · rw [show srvHdrFields csub = List.replicate 0 (zero_val google_golang_org.grpc.headerField) ++
          [google_golang_org.grpc.headerField.mk go!":status" go!"200"] ++
          [google_golang_org.grpc.headerField.mk go!"content-type" (grpcHdr.contentTypeOf csub)]
        from rfl]
      iexact Hhf
    iunfold srvBlockUpd at Hupd
    iexact Hupd
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, -, -, -, -, -, #Hstats, -, -, -, -, #Hsk⟩
  rcases Herr with rfl | ⟨d, rfl⟩
  · wp_auto
    icases Hsk with (%hnil | #Hok)
    · rw [hnil]
      wp_auto
      iapply HΦ
      iframe
      ipureintro; left; rfl
    · icases Hsok with (%hn | #Hsco)
      · iunfold grpcStatsHandlerOk at Hok
        icases Hok with ⟨%hi, %Hshi, -⟩
        rw [Hshi] at hn; cases hn
      iunfold grpcStatsHandlerOk at Hok
      icases Hok with ⟨%hi, %Hshi, #Hm⟩
      icases Hm with ⟨-, -, -, #HR⟩
      rw [Hshi]
      wp_auto
      wp_apply (wp_Context s (GoInterface.ok ci) dq) $$ [Hctx] as Hctx
      · iexact Hctx
      wp_apply (metadata.MD.Copy.wp_ptr wp_Copy
          (structFieldRef google_golang_org.grpc.serverTransportStream go!"header" s) dqh
          map.nil ∅ dq (fun _ => []) dq) $$ [Hhd] as %out ⟨Hhd, -, -, %m', Hout, %Hk, Hvs⟩
      · iframe Hhd
        isplitl []
        · ileft; ipureintro; exact ⟨rfl, rfl⟩
        iapply BigSepM.bigSepM_empty.2
        iempintro
      wp_alloc l as Hl
      ipersist Hl
      (try wp_auto)
      have hm' : m' = ∅ := GMap.map_eq fun k => by
        have := Hk k
        cases h : m' !! k with
        | none => rfl
        | some _ => simp [h] at this
      subst hm'
      imod ownMap_persist _ _ _ $$ Hout with #Hout
      wp_apply HR $$ %ci %cd %_ []
      · iframe #
        iunfold rpcEvIs
        iexists l
        iright; iright; iright; ileft
        iexists _
        iframe #
        isplitl []
        · ipureintro; exact ⟨rfl, rfl⟩
        iunfold statsMDIs
        iright
        iexists ∅
        iframe #
        iapply BigSepM.bigSepM_empty.2
        iempintro
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; left; rfl
  · ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hctxp
    icases Hci0 with ⟨-, -, ⟨%ec, #Hec, -⟩, -⟩
    ihave #Hce := _root_.Perennial.context.isCtxErr_of_Canceled ec $$ Hctxp Hec
    (try wp_auto)
    wp_apply (wp_contextErr ec) $$ [] as %ce ⟨%hce, -, -⟩
    · iframe #
    (try wp_auto)
    wp_apply (wp_closeStream s _) $$ []
    · iframe #
      ipureintro; exact hce.1
    (try wp_auto)
    iapply HΦ
    iframe
    ipureintro; right; exact ⟨d, rfl⟩

end proof

end EtcdGrove
end Perennial
