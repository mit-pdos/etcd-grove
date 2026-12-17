/-
Proof of `Spec/google_golang_org/grpc/serverTransportStream__Write.lean` over the model's body (#81 stage
A13): `headerSent` read under `hdrMu` (`srvHdrLk`); not sent, `SendHeader(nil)`; sent, `getState` and
`streamContextErr`; then `getState`, `streamContextErr`, or the data frame (`Materialize`, `appendData` onto
`nil`: `dataFrame bs`) written with `write`, a write error ending the stream (`closeStream`, canceled:
`contextErr(context.Canceled)`, as grpc-go's `Close` after its writer fails).
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__Write
public import Spec.google_golang_org.grpc.serverTransportStream__SendHeader
public import Spec.google_golang_org.grpc.serverTransportStream__getState
public import Spec.google_golang_org.grpc.serverTransportStream__streamContextErr
public import Spec.google_golang_org.grpc.serverTransportStream__closeStream
public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.serverTransport__write
public import Spec.google_golang_org.grpc.appendData
public import Spec.google_golang_org.grpc.mem.BufferSlice__Materialize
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
/-- `Write`'s tail, with the header part `Hh` settled: `getState`, then `streamContextErr` or the data frame. -/
local macro "write_tail" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply (wp_getState s) $$ [] as %st2
  · iframe #
  iintro -
  (try wp_auto)
  by_cases hd2 : st2 = W32 3
  · simp only [hd2, _root_.decide_true]
    (try wp_auto)
    wp_apply (wp_streamContextErr s t Svc Ps sc γ ci cd dq dq) $$ [Hst Hctx]
      as %e ⟨Hst, Hctx, %He, -⟩
    · iframe #
      iframe
    (try wp_auto)
    iapply HΦ
    iframe
    isplitl []
    · ipureintro; right; exact He
    iright
    iframe Hdu
    ipureintro; exact srvEndErr_ne_nil He
  · simp only [hd2, _root_.decide_false]
    (try wp_auto)
    wp_method_call
    wp_call
    (try wp_auto)
    wp_apply (wp_Materialize data k cs (by rw [hflat]; omega)) $$ [Hms] as %out ⟨Hms, Hout, -⟩
    · iexact Hms
    (try wp_auto)
    wp_apply (wp_appendData slice.nil [] hdr (grpcMsgHdr bs) dqh out cs.flatten (DFrac.own 1))
      $$ [Hhdr Hout] as %r ⟨Hr, -, Hhdr, -⟩
    · iframe
      isplitl []
      · iapply ownSlice_nil
      iapply ownSliceCap_nil
    (try wp_auto)
    wp_apply (wp_write t Svc Ps sc γ r (DFrac.own 1) (.data bs) Qd) $$ [Hr Hdu]
      as %err ⟨-, HQd, %Herr⟩
    · iframe #
      isplitl [Hr]
      · rw [show srvFrameBytes (.data bs) = [] ++ frameData :: (grpcMsgHdr bs ++ cs.flatten) by
          simp [srvFrameBytes, dataFrame, hflat]]
        iexact Hr
      isplitl []
      · ipureintro; exact hlen
      iunfold srvFrameUpd at Hdu
      iexact Hdu
    rcases Herr with rfl | ⟨d, rfl⟩
    · (try wp_auto)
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
      ipureintro; right; left; exact ⟨d, rfl⟩))

theorem grpc.serverTransportStream.Write.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_SendHeader : grpc.serverTransportStream.SendHeader.spec (GF := GF) (hG := hG))
    (wp_getState : grpc.serverTransportStream.getState.spec (GF := GF) (hG := hG))
    (wp_streamContextErr : grpc.serverTransportStream.streamContextErr.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.serverTransportStream.closeStream.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_write : grpc.serverTransport.write.spec (GF := GF) (hG := hG))
    (wp_appendData : grpc.appendData.spec (GF := GF) (hG := hG))
    (wp_Materialize : grpc.mem.BufferSlice__Materialize.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.Write.spec (GF := GF) (hG := hG) := by
  intro s t Svc Ps sc γ csub ci cd dq hdr dqh data k cs bs wo Qh Qd hflat hlen
  wp_start as ⟨#Hsh, #Hmu, Hst, #Ht, Hcs, Hsc, Hctx, #Hci, #Hsok, Hhdr, Hms, Hhu, Hdu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlk, HR⟩
  iunfold srvHdrLk at HR
  icases HR with ⟨%hs, Hhd, Htr, Hhs⟩
  (try wp_auto)
  cases hs
  · -- not sent: unlock, `SendHeader(nil)`
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
    · inext
      iunfold srvHdrLk
      iexists false
      iframe
    (try wp_auto)
    wp_apply (wp_SendHeader s t Svc Ps sc γ csub ci cd dq Qh) $$ [Hst Hcs Hsc Hctx Hhu]
      as %e1 ⟨Hst, Hcs, Hsc, Hctx, %He1, Hh⟩
    · iframe #
      iframe
    rcases He1 with rfl | He1
    · ihave Hh : iprop((∃ f, ⌜srvBlockFrame frameHeader (hfPairs (srvHdrFields csub)) f⌝ ∗ Qh f) ∨
          srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Qh) $$ [Hh]
      · icases Hh with (Hh | ⟨%hc, -⟩)
        · ileft; iexact Hh
        · exact absurd rfl hc
      write_tail
    · obtain ⟨e1i, rfl⟩ : ∃ e1i, e1 = GoInterface.ok e1i := by
        cases e1 with
        | nil => exact absurd rfl (srvEndErr_ne_nil He1)
        | ok i => exact ⟨i, rfl⟩
      (try wp_auto)
      iapply HΦ
      iframe
      isplitl []
      · ipureintro; right; exact He1
      isplitl [Hh]
      · icases Hh with (Hh | ⟨-, Hh⟩)
        · ileft; iexact Hh
        · iright; iexact Hh
      iright
      iframe Hdu
      ipureintro; exact srvEndErr_ne_nil He1
  · -- sent: unlock, the stream done gives `streamContextErr`
    (try wp_auto)
    wp_apply wp_Unlock $$ [$Hmu $Hlk Hhd Htr Hhs]
    · inext
      iunfold srvHdrLk
      iexists true
      iframe
    (try wp_auto)
    wp_apply (wp_getState s) $$ [] as %st1
    · iframe #
    iintro -
    (try wp_auto)
    by_cases hd1 : st1 = W32 3
    · simp only [hd1, _root_.decide_true]
      (try wp_auto)
      wp_apply (wp_streamContextErr s t Svc Ps sc γ ci cd dq dq) $$ [Hst Hctx]
        as %e ⟨Hst, Hctx, %He, -⟩
      · iframe #
        iframe
      (try wp_auto)
      iapply HΦ
      iframe
      isplitl []
      · ipureintro; right; exact He
      iright
      iframe Hdu
      ipureintro; exact srvEndErr_ne_nil He
    simp only [hd1, _root_.decide_false]
    ihave Hh : iprop((∃ f, ⌜srvBlockFrame frameHeader (hfPairs (srvHdrFields csub)) f⌝ ∗ Qh f) ∨
        srvBlockUpd Svc sc γ frameHeader (srvHdrFields csub) Qh) $$ [Hhu]
    · iright; iexact Hhu
    write_tail

end proof

end EtcdGrove
end Perennial
