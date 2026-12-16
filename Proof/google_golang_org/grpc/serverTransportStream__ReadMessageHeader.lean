/-
The proof of `grpc.serverTransportStream.ReadMessageHeader`
(`Spec/google_golang_org/grpc/serverTransportStream__ReadMessageHeader.lean`): a loop whose
invariant is the caller's resources: first a non-blocking `select` on the context's Done channel (done:
`modelChoose`, which may return `contextErr(ctx.Err())` at once, grpc-go's select picking ctxDone over
a queued item); then `recv.take`; on an item, its header copied (`m.hdr[:]`, the
array as a slice) or its error returned; on an empty queue, a `select` on the context's Done channel
(`isContextDone_receive`: then `Err()` and `contextErr`) and the queue's signal channel (a broadcast
channel: then the next iteration).
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__ReadMessageHeader
public import Spec.google_golang_org.grpc.recvQueue__take
public import Spec.google_golang_org.grpc.modelChoose
public import Proof.google_golang_org.grpc.InvGrpcRead

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.cache.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.serverTransportStream.ReadMessageHeader.wp_proof
    (wp_take : grpc.recvQueue.take.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_modelChoose : grpc.modelChoose.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.ReadMessageHeader.spec (GF := GF) (hG := hG) := by
  intro s q I Q ci cd dq hs h0 pm hp
  wp_start as ⟨#Hrecv, #Hq, Hctx, #Hci, Hh, %hlen, Hpend, Hhp, HU⟩
  wp_auto
  wp_for
  -- the context check: a done context may win over a queued item (`modelChoose`)
  ihave #Hcd0 : _root_.Perennial.context.isContextDef ci cd $$ [Hci]
  · iexact Hci
  unfold _root_.Perennial.context.isContextDef
  icases Hcd0 with ⟨-, #HDone0, #HErr0, -⟩
  (try wp_auto)
  wp_apply HDone0 $$ [] as %dch0 %γch0 #Hdc0
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch0, γch0
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply _root_.Perennial.context.isContextDone_is_chan $$ Hdc0
      iapply blocking_rcv_implies_nonblocking
      iapply _root_.Perennial.context.isContextDone_receive _ _ _ _ $$ Hdc0
      iintro ⟨#HPD0, #HCl0⟩
      wp_auto
      wp_apply wp_modelChoose as %b -
      cases b
      · (try wp_auto)
        wp_apply wp_take q I Q $$ [$Hq $HU] as %m %ok %ch Hr
        icases Hr with (⟨%hok, HQ⟩ | ⟨%hok, #Hsig, HU⟩)
        · subst hok
          wp_auto
          cases hem : m.err' with
          | ok ei =>
            dsimp only
            wp_auto
            wp_for_post
            iapply HΦ
            iframe Hctx
            iright; ileft
            iexists m
            iframe
            ipureintro; exact ⟨by simp [hem], rfl⟩
          | nil =>
            dsimp only
            wp_auto
            icases typedPointsto_not_null_dup _ _ _ $$ m with ⟨m, %Hmnn⟩
            iStructNamedPrefix m "m"
            ihave Hmh := grpcArray_slice0 _ 5 _ (by decide) $$ mhdr
            ihave %Hl5 := ownSlice_len _ _ _ $$ Hmh
            wp_apply (wp_slice_copy (V := w8) hs h0 _ m.hdr'.arr (DFrac.own 1)) $$ [$Hh $Hmh]
              as %n ⟨-, Hh, Hmh⟩
            ihave mhdr := grpcSlice0_array _ 5 m.hdr'.arr ⟨by decide, by decide⟩ $$ Hmh
            ihave m := typedPointsto_combine _ m (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
            · simp only [TypedPointsto.typedPointstoDef]
              iframe
            have hl5 : m.hdr'.arr.length = 5 := by
              rw [Hl5.1]; rfl
            have hhd : m.hdr'.arr.take h0.length ++ h0.drop m.hdr'.arr.length = m.hdr'.arr := by
              rw [hlen, hl5, List.drop_of_length_le (by omega), List.append_nil,
                List.take_of_length_le (by omega)]
            rw [hhd]
            wp_auto
            wp_for_post
            iapply HΦ
            iframe Hctx
            ileft
            iexists m
            iframe
            ipureintro; exact ⟨hem, rfl⟩
        · subst hok
          wp_auto
          ihave #Hcd : _root_.Perennial.context.isContextDef ci cd $$ [Hci]
          · iexact Hci
          unfold _root_.Perennial.context.isContextDef
          icases Hcd with ⟨-, #HDone, #HErr, -⟩
          wp_apply HDone $$ [] as %dch %γch #Hdc
          wp_apply_core chan.wp_select_blocking
          iapply BigAndL.bigAndL_cons.2
          isplit
          · dsimp only [chan.blockingClausePre]
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, γch
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply _root_.Perennial.context.isContextDone_is_chan $$ Hdc
            iapply _root_.Perennial.context.isContextDone_receive _ _ _ _ $$ Hdc
            iintro ⟨#HPD, #HCl⟩
            wp_auto
            ispecialize HErr $$ %Broadcast.Done
            wp_apply HErr $$ [HCl] as %err %hne Hce
            · iexact HCl
            simp only [hne, ite_false]
            wp_apply wp_contextErr err $$ [Hce] as %e ⟨%he, #Hok, #Hm⟩
            · iright; iexact Hce
            wp_for_post
            iapply HΦ
            iframe Hctx
            iright; iright
            iframe
            isplitr
            · ipureintro; exact he
            iframe Hok HPD
            icases Hm with ⟨%mm, %cc, %hc, #Hd, #Hc⟩
            iexists mm, cc
            iframe Hd Hc
            ipureintro
            simp only [google_golang_org.grpc.codes.OK]
            intro h
            exact hc (go.intoVal_inj h)
          iapply BigAndL.bigAndL_cons.2
          isplit
          · dsimp only [chan.blockingClausePre]
            iunfold recvSignal at Hsig
            icases Hsig with ⟨%γs, #Hbc⟩
            iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γs
            isplitr
            · ipureintro; rfl
            isplitr
            · iapply ownBroadcastChan_is_chan $$ Hbc
            iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
            iintro ⟨-, -⟩
            wp_auto
            wp_for_post
            iframe
          iapply BigAndL.bigAndL_nil.2
          itrivial
      · (try wp_auto)
        ispecialize HErr0 $$ %Broadcast.Done
        wp_apply HErr0 $$ [HCl0] as %err %hne Hce
        · iexact HCl0
        simp only [hne, ite_false]
        wp_apply wp_contextErr err $$ [Hce] as %e ⟨%he, #Hok, #Hm⟩
        · iright; iexact Hce
        wp_for_post
        iapply HΦ
        iframe Hctx
        iright; iright
        iframe
        isplitr
        · ipureintro; exact he
        iframe Hok HPD0
        icases Hm with ⟨%mm, %cc, %hc, #Hd, #Hc⟩
        iexists mm, cc
        iframe Hd Hc
        ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        intro h
        exact hc (go.intoVal_inj h)
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · (try wp_auto)
    wp_apply wp_take q I Q $$ [$Hq $HU] as %m %ok %ch Hr
    icases Hr with (⟨%hok, HQ⟩ | ⟨%hok, #Hsig, HU⟩)
    · subst hok
      wp_auto
      cases hem : m.err' with
      | ok ei =>
        dsimp only
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Hctx
        iright; ileft
        iexists m
        iframe
        ipureintro; exact ⟨by simp [hem], rfl⟩
      | nil =>
        dsimp only
        wp_auto
        icases typedPointsto_not_null_dup _ _ _ $$ m with ⟨m, %Hmnn⟩
        iStructNamedPrefix m "m"
        ihave Hmh := grpcArray_slice0 _ 5 _ (by decide) $$ mhdr
        ihave %Hl5 := ownSlice_len _ _ _ $$ Hmh
        wp_apply (wp_slice_copy (V := w8) hs h0 _ m.hdr'.arr (DFrac.own 1)) $$ [$Hh $Hmh]
          as %n ⟨-, Hh, Hmh⟩
        ihave mhdr := grpcSlice0_array _ 5 m.hdr'.arr ⟨by decide, by decide⟩ $$ Hmh
        ihave m := typedPointsto_combine _ m (DFrac.own 1) Hmnn $$ [mhdr mdata merr]
        · simp only [TypedPointsto.typedPointstoDef]
          iframe
        have hl5 : m.hdr'.arr.length = 5 := by
          rw [Hl5.1]; rfl
        have hhd : m.hdr'.arr.take h0.length ++ h0.drop m.hdr'.arr.length = m.hdr'.arr := by
          rw [hlen, hl5, List.drop_of_length_le (by omega), List.append_nil,
            List.take_of_length_le (by omega)]
        rw [hhd]
        wp_auto
        wp_for_post
        iapply HΦ
        iframe Hctx
        ileft
        iexists m
        iframe
        ipureintro; exact ⟨hem, rfl⟩
    · subst hok
      wp_auto
      ihave #Hcd : _root_.Perennial.context.isContextDef ci cd $$ [Hci]
      · iexact Hci
      unfold _root_.Perennial.context.isContextDef
      icases Hcd with ⟨-, #HDone, #HErr, -⟩
      wp_apply HDone $$ [] as %dch %γch #Hdc
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_cons.2
      isplit
      · dsimp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, γch
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply _root_.Perennial.context.isContextDone_is_chan $$ Hdc
        iapply _root_.Perennial.context.isContextDone_receive _ _ _ _ $$ Hdc
        iintro ⟨#HPD, #HCl⟩
        wp_auto
        ispecialize HErr $$ %Broadcast.Done
        wp_apply HErr $$ [HCl] as %err %hne Hce
        · iexact HCl
        simp only [hne, ite_false]
        wp_apply wp_contextErr err $$ [Hce] as %e ⟨%he, #Hok, #Hm⟩
        · iright; iexact Hce
        wp_for_post
        iapply HΦ
        iframe Hctx
        iright; iright
        iframe
        isplitr
        · ipureintro; exact he
        iframe Hok HPD
        icases Hm with ⟨%mm, %cc, %hc, #Hd, #Hc⟩
        iexists mm, cc
        iframe Hd Hc
        ipureintro
        simp only [google_golang_org.grpc.codes.OK]
        intro h
        exact hc (go.intoVal_inj h)
      iapply BigAndL.bigAndL_cons.2
      isplit
      · dsimp only [chan.blockingClausePre]
        iunfold recvSignal at Hsig
        icases Hsig with ⟨%γs, #Hbc⟩
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γs
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply ownBroadcastChan_is_chan $$ Hbc
        iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
        iintro ⟨-, -⟩
        wp_auto
        wp_for_post
        iframe
      iapply BigAndL.bigAndL_nil.2
      itrivial

end proof

end EtcdGrove
end Perennial
