/-
The proof of `grpc.clientTransportStream.waitOnHeader`
(`Spec/google_golang_org/grpc/clientTransportStream__waitOnHeader.lean`): a blocking select on the
context's `Done()` and the header channel (`broadcast_chan_receive`: its payload, `recvCompress`
frozen); on the context's end, `contextErr` and `Close`'s spec, then a receive on the header channel.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__waitOnHeader
public import Spec.google_golang_org.grpc.clientTransportStream__Close
public import Spec.google_golang_org.grpc.contextErr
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

theorem grpc.clientTransportStream.waitOnHeader.wp_proof
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG))
    (wp_Close : grpc.clientTransportStream.Close.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.waitOnHeader.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I ci cd
  wp_start as ⟨#Hs, #Hctx, #Hrst, HU⟩
  ihave #HsH : (cliStreamH s cs Svc Pc fs κ ent γ E I : IProp GF) $$ []
  · iexact Hs
  iunfold cliStreamH at Hs
  icases Hs with ⟨%γc, %addrs, %ics, %dopts, %Ok, #Hcc, #Hconn, #Hctxf, #Hmeth, #Hmax, #Hrecv,
    #Hhch, #Hdch, #Hca, #Hcis, #Hq, #Hcore, #Hbh, #Hbd, #Hwmu, #Hmu⟩
  iunfold cliCtxOk at Hctx
  icases Hctx with ⟨%hci, #Hci⟩
  wp_auto
  rw [hci]
  ihave #Hcd : _root_.Perennial.context.isContextDef ci cd $$ [Hci]
  · iexact Hci
  unfold _root_.Perennial.context.isContextDef
  icases Hcd with ⟨-, #HDone, #HErr, -⟩
  wp_apply HDone $$ [] as %dch %γch #Hdc
  (try wp_auto)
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
    (try wp_auto)
    ispecialize HErr $$ %Broadcast.Done
    wp_apply HErr $$ [HCl] as %err1 %hne1 Hce1
    · iexact HCl
    simp only [hne1, ite_false]
    wp_apply wp_contextErr err1 $$ [Hce1] as %e1 ⟨%he1, #Hok1, #Hm1⟩
    · iright; iexact Hce1
    icases Hm1 with ⟨%m1, %c1, %hc1, #Hd1, #Hc1⟩
    (try wp_auto)
    wp_apply wp_Close s cs Svc Pc fs κ ent γ E I e1 m1 c1 $$ [HU]
    · iframe #
      iintro %σ' %st %hσ #Hcv HE
      have hc1' : (#c1 : val) ≠ google_golang_org.grpc.codes.OK := fun h => hc1 (go.intoVal_inj h)
      imod HU $$ %σ' %e1 %st %c1 %m1 %hσ %he1 Hok1 %hc1' Hcv HPD HE with ⟨HE, HI⟩
      imodintro
      iframe HE
      iright; iexact HI
    (try wp_auto)
    ihave #Hhc := ownBroadcastChan_is_chan _ _ _ _ $$ Hbh
    wp_bind (App (Val (chan.receive _)) (Val #cs.hch))
    wp_apply_core chan.wp_receive (V := Unit) cs.hch γ.hch $$ Hhc
    iintro -
    iapply broadcast_chan_receive cs.hch γ.hch (cliHdrP s) _ .Unknown $$ Hbh
    iintro ⟨#HP, Hdn⟩
    (try wp_auto)
    iapply HΦ
    iframe HP Hdn
  iapply BigAndL.bigAndL_cons.2
  isplit
  · dsimp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, cs.hch, γ.hch
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hbh
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hbh
    iintro ⟨#HP, Hdn⟩
    (try wp_auto)
    iapply HΦ
    iframe HP Hdn
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
