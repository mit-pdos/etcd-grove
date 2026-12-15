/-
Proof of `Spec/google_golang_org/grpc/serverTransportStream__WriteStatus.lean` over the model's body (#81
stage A12): `hdrMu` locked with a deferred unlock (`srvHdrLk`), `getState`, the trailer fields
(`grpcutil.ContentType`, `Status.Code`/`Message`, `strconv.Itoa`, `encodeGrpcMessage`), `RawStatusProto`'s
and `GetDetails`' bodies read through `srvStatusNoDetails` (no details: no `grpc-status-details-bin`), the
`nil` trailer's fields (none), `writeHeaderBlock`, `closeStream(contextErr(context.Canceled))`, and the
stats handler's `HandleRPC` on the persisted `OutTrailer` event.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__WriteStatus
public import Spec.google_golang_org.grpc.serverTransportStream__getState
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.serverTransportStream__Context
public import Spec.google_golang_org.grpc.serverTransport__writeHeaderBlock
public import Spec.google_golang_org.grpc.internal.grpcutil.ContentType
public import Spec.google_golang_org.grpc.appendHeaderFieldsFromMD
public import Spec.google_golang_org.grpc.encodeGrpcMessage
public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.status.Status__Code
public import Spec.google_golang_org.grpc.status.Status__Message
public import Proof.google_golang_org.grpc.metadata.CopyPtr
public import Spec.strconv.Itoa
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

theorem grpc.serverTransportStream.WriteStatus.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_getState : grpc.serverTransportStream.getState.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG))
    (wp_Context : grpc.serverTransportStream.Context.spec (GF := GF) (hG := hG))
    (wp_writeHeaderBlock : grpc.serverTransport.writeHeaderBlock.spec (GF := GF) (hG := hG))
    (wp_ContentType : grpcutil.ContentType.spec (GF := GF) (hG := hG))
    (wp_appendHeaderFieldsFromMD : grpc.appendHeaderFieldsFromMD.spec (GF := GF) (hG := hG))
    (wp_encodeGrpcMessage : grpc.encodeGrpcMessage.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_Code : status.Status.Code.spec (GF := GF) (hG := hG))
    (wp_Message : status.Status.Message.spec (GF := GF) (hG := hG))
    (wp_Copy : metadata.MD.Copy.spec (GF := GF) (hG := hG))
    (wp_Itoa : strconv.Itoa.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.WriteStatus.spec (GF := GF) (hG := hG) := by
  intro s t Svc Ps sc γ csub ci cd dq st c m Qt
  wp_start as ⟨#Hsh, #Hmu, Hst, #Ht, Hcs, Hctx, #Hci, #Hsok, #Hsta, #Hnd, Hupd⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvHdrLk at HR
  icases HR with ⟨%hs, Hhd, Htr, Hhs⟩
  (try wp_auto)
  wp_apply (wp_getState s) $$ [] as %st0
  · iframe #
  iintro -
  (try wp_auto)
  by_cases hd : st0 = W32 3
  · simp only [hd, _root_.decide_true]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
    · inext
      iunfold srvHdrLk
      iexists hs
      iframe
    (try wp_auto)
    iapply HΦ
    iframe
    isplitl []
    · ipureintro; left; rfl
    iright
    iframe Hupd
    ipureintro; rfl
  simp only [hd, _root_.decide_false]
  (try wp_auto)
  wp_apply (wp_slice_make3 (V := google_golang_org.grpc.headerField)
    (t := google_golang_org.grpc.headerField.ty) (W64 0) (W64 2) (by word)) as %hf0 ⟨Hhf, Hcap, -⟩
  (try wp_auto)
  cases hs
  · -- not sent: a trailers-only response
    (try wp_auto)
    append_hf
    wp_apply wp_ContentType
    append_hf
    (try wp_auto)
    wp_apply (wp_Code st c m) $$ []
    · iexact Hsta
    (try wp_auto)
    wp_apply wp_Itoa as %cstr %Hcstr
    append_hf
    wp_apply (wp_Message st c m) $$ []
    · iexact Hsta
    (try wp_auto)
    wp_apply wp_encodeGrpcMessage
    append_hf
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
    wp_apply wp_appendHeaderFieldsFromMD
    (try wp_auto)
    simp only [google_golang_org.grpc.frameTrailer]
    rw [show (W8 6 : w8) = frameTrailer from rfl]
    wp_apply (wp_writeHeaderBlock t Svc Ps sc γ frameTrailer hsl (srvTrailerFields true csub c m)
        (DFrac.own 1) (Qt true) (Or.inr rfl)) $$ [Hhf Hupd] as %err ⟨Hhf, Hf, %Herr⟩
    · iframe #
      isplitl [Hhf]
      · rw [show srvTrailerFields true csub c m =
            List.replicate 0 (zero_val google_golang_org.grpc.headerField) ++ [google_golang_org.grpc.headerField.mk go!":status" go!"200"] ++
            [google_golang_org.grpc.headerField.mk go!"content-type" (grpcHdr.contentTypeOf csub)] ++ [google_golang_org.grpc.headerField.mk go!"grpc-status" cstr] ++
            [google_golang_org.grpc.headerField.mk go!"grpc-message" (grpcHdr.grpcMsgEnc m)] by
          subst Hcstr; rfl]
        iexact Hhf
      ispecialize Hupd $$ %true
      iunfold srvBlockUpd at Hupd
      iexact Hupd
    -- `closeStream(contextErr(context.Canceled))`
    ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hctxp
    icases Hci0 with ⟨-, -, ⟨%ec, #Hec, -⟩, -⟩
    ihave #Hce := _root_.Perennial.context.isCtxErr_of_Canceled ec $$ Hctxp Hec
    (try wp_auto)
    wp_apply (wp_contextErr ec) $$ [] as %e ⟨%he, -, -⟩
    · iframe #
    (try wp_auto)
    wp_apply (wp_closeStream s e) $$ []
    · iframe #
      ipureintro; exact he.1
    (try wp_auto)
    -- the stats handler, on success
    iunfold srvTransIs at Ht
    icases Ht with ⟨%dch, %γd, -, -, -, -, -, #Hstats, -, -, -, -, #Hsk⟩
    rcases Herr with rfl | ⟨dw, rfl⟩
    · (try wp_auto)
      icases Hsk with (%hnil | #Hok)
      · rw [hnil]
        (try wp_auto)
        wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
        · inext
          iunfold srvHdrLk
          iexists true
          iframe
        (try wp_auto)
        iapply HΦ
        iframe
        ipureintro; left; rfl
      icases Hsok with (%hn | #Hsco)
      · iunfold grpcStatsHandlerOk at Hok
        icases Hok with ⟨%hi, %Hshi, -⟩
        rw [Hshi] at hn; cases hn
      iunfold grpcStatsHandlerOk at Hok
      icases Hok with ⟨%hi, %Hshi, #Hm⟩
      icases Hm with ⟨-, -, -, #HR⟩
      rw [Hshi]
      (try wp_auto)
      wp_apply (wp_Context s (GoInterface.ok ci) dq) $$ [Hctx] as Hctx
      · iexact Hctx
      wp_apply (metadata.MD.Copy.wp_ptr wp_Copy
          (structFieldRef google_golang_org.grpc.serverTransportStream go!"trailer" s)
          (DFrac.own 1) map.nil ∅ (DFrac.own 1) (fun _ => []) (DFrac.own 1)) $$ [Htr]
          as %out ⟨Htr, -, -, %m', Hout, %Hk, Hvs⟩
      · iframe Htr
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
        iright; iright; iright; iright; iright; ileft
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
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; left; rfl
    · (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; right; exact ⟨dw, rfl⟩
  · (try wp_auto)
    (try wp_auto)
    wp_apply (wp_Code st c m) $$ []
    · iexact Hsta
    (try wp_auto)
    wp_apply wp_Itoa as %cstr %Hcstr
    append_hf
    wp_apply (wp_Message st c m) $$ []
    · iexact Hsta
    (try wp_auto)
    wp_apply wp_encodeGrpcMessage
    append_hf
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
    wp_apply wp_appendHeaderFieldsFromMD
    (try wp_auto)
    simp only [google_golang_org.grpc.frameTrailer]
    rw [show (W8 6 : w8) = frameTrailer from rfl]
    wp_apply (wp_writeHeaderBlock t Svc Ps sc γ frameTrailer hsl (srvTrailerFields false csub c m)
        (DFrac.own 1) (Qt false) (Or.inr rfl)) $$ [Hhf Hupd] as %err ⟨Hhf, Hf, %Herr⟩
    · iframe #
      isplitl [Hhf]
      · rw [show srvTrailerFields false csub c m =
            List.replicate 0 (zero_val google_golang_org.grpc.headerField) ++
            [google_golang_org.grpc.headerField.mk go!"grpc-status" cstr] ++ [google_golang_org.grpc.headerField.mk go!"grpc-message" (grpcHdr.grpcMsgEnc m)] by
          subst Hcstr; rfl]
        iexact Hhf
      ispecialize Hupd $$ %false
      iunfold srvBlockUpd at Hupd
      iexact Hupd
    -- `closeStream(contextErr(context.Canceled))`
    ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    ihave #Hci0 := _root_.Perennial.context.isInit_access $$ Hctxp
    icases Hci0 with ⟨-, -, ⟨%ec, #Hec, -⟩, -⟩
    ihave #Hce := _root_.Perennial.context.isCtxErr_of_Canceled ec $$ Hctxp Hec
    (try wp_auto)
    wp_apply (wp_contextErr ec) $$ [] as %e ⟨%he, -, -⟩
    · iframe #
    (try wp_auto)
    wp_apply (wp_closeStream s e) $$ []
    · iframe #
      ipureintro; exact he.1
    (try wp_auto)
    -- the stats handler, on success
    iunfold srvTransIs at Ht
    icases Ht with ⟨%dch, %γd, -, -, -, -, -, #Hstats, -, -, -, -, #Hsk⟩
    rcases Herr with rfl | ⟨dw, rfl⟩
    · (try wp_auto)
      icases Hsk with (%hnil | #Hok)
      · rw [hnil]
        (try wp_auto)
        wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
        · inext
          iunfold srvHdrLk
          iexists true
          iframe
        (try wp_auto)
        iapply HΦ
        iframe
        ipureintro; left; rfl
      icases Hsok with (%hn | #Hsco)
      · iunfold grpcStatsHandlerOk at Hok
        icases Hok with ⟨%hi, %Hshi, -⟩
        rw [Hshi] at hn; cases hn
      iunfold grpcStatsHandlerOk at Hok
      icases Hok with ⟨%hi, %Hshi, #Hm⟩
      icases Hm with ⟨-, -, -, #HR⟩
      rw [Hshi]
      (try wp_auto)
      wp_apply (wp_Context s (GoInterface.ok ci) dq) $$ [Hctx] as Hctx
      · iexact Hctx
      wp_apply (metadata.MD.Copy.wp_ptr wp_Copy
          (structFieldRef google_golang_org.grpc.serverTransportStream go!"trailer" s)
          (DFrac.own 1) map.nil ∅ (DFrac.own 1) (fun _ => []) (DFrac.own 1)) $$ [Htr]
          as %out ⟨Htr, -, -, %m', Hout, %Hk, Hvs⟩
      · iframe Htr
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
        iright; iright; iright; iright; iright; ileft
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
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; left; rfl
    · (try wp_auto)
      wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
      · inext
        iunfold srvHdrLk
        iexists true
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      ipureintro; right; exact ⟨dw, rfl⟩

end proof

end EtcdGrove
end Perennial
