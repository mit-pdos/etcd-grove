/-
The proof of `grpc.clientTransportStream.ReadMessageHeader`
(`Spec/google_golang_org/grpc/clientTransportStream__ReadMessageHeader.lean`): the server's proof's
loop (`serverTransportStream__ReadMessageHeader.lean`): `take`'s item through `gotMessage`'s spec, or,
on an empty queue, a blocking select on the context's `Done()` (then `contextErr` twice, `Convert`,
and `closeStream`'s spec with a cancel, at the caller's law) and the queue's signal.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__ReadMessageHeader
public import Spec.google_golang_org.grpc.clientTransportStream__gotMessage
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.recvQueue__take
public import Spec.google_golang_org.grpc.contextErr
public import Spec.google_golang_org.grpc.status.Convert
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

theorem grpc.clientTransportStream.ReadMessageHeader.wp_proof
    (wp_take : grpc.recvQueue.take.spec (GF := GF) (hG := hG))
    (wp_gotMessage : grpc.clientTransportStream.gotMessage.spec (GF := GF) (hG := hG))
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_Convert : status.Convert.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.ReadMessageHeader.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I Q ci cd hs h0 pm hp
  wp_start as ⟨#Hs, #Hctx, #Hrst, Hh, %hlen, Hpend, Hhp, HU, #HL⟩
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  ihave #Hmd := cliMdOk_nil (GF := GF)
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctxf, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliCtxOk at Hctx
  icases Hctx with ⟨%hci, #Hci⟩
  wp_auto
  wp_for
  wp_apply wp_take cs.q I Q $$ [$Hq $HU] as %m %ok %ch Hr
  icases Hr with (⟨%hok, HQ⟩ | ⟨%hok, #Hsig, HU⟩)
  · subst hok
    wp_auto
    wp_apply wp_gotMessage s m hs h0 pm hp $$ [$Hpend $Hhp $Hh] as %err Hg
    · ipureintro; exact hlen
    (try wp_auto)
    wp_for_post
    iapply HΦ
    icases Hg with (⟨%h1, Hh, Hpend, Hhp⟩ | ⟨%h1, Hh, Hpend, Hhp⟩)
    · ileft
      iexists m
      iframe
      ipureintro; exact h1
    · iright
      iexists m
      iframe
      ipureintro; exact h1
  · subst hok
    wp_auto
    rw [hci]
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
      wp_apply HErr $$ [HCl] as %err1 %hne1 Hce1
      · iexact HCl
      simp only [hne1, ite_false]
      wp_apply wp_contextErr err1 $$ [Hce1] as %e1 ⟨%he1, #Hok1, -⟩
      · iright; iexact Hce1
      (try wp_auto)
      wp_apply HErr $$ [HCl] as %err2 %hne2 Hce2
      · iexact HCl
      simp only [hne2, ite_false]
      wp_apply wp_contextErr err2 $$ [Hce2] as %e2 ⟨-, #Hok2, #Hm2⟩
      · iright; iexact Hce2
      icases Hm2 with ⟨%m2, %c2, %hc2, #Hd2, #Hc2⟩
      wp_apply wp_Convert e2 m2 c2 $$ [] as %st ⟨#Hcv1, #Hcv2⟩
      · iframe #
      (try wp_auto)
      wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I e1 true st map.nil ∅ $$ []
      · iframe #
        iintro %σ' %hσ HE -
        rw [GMap.map_size_empty]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        ihave #Hcv : convStatusIs st c2 m2 $$ []
        · iunfold convStatusIs; iframe Hcv1 Hcv2
        have hc2' : (#c2 : val) ≠ google_golang_org.grpc.codes.OK :=
          fun h => hc2 (go.intoVal_inj h)
        imod HL $$ %σ' %e1 %st %c2 %m2 %hσ %he1 Hok1 %hc2' Hcv HPD HE with ⟨HE, HI⟩
        imodintro
        iframe HE
        iright; iexact HI
      (try wp_auto)
      wp_for_post
      iframe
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
