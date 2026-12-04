/-
Proof of `Spec/google_golang_org/grpc/serverTransportStream__streamContextErr.lean` over the model's
body (#81 stage A6): a non-blocking `select` on the connection's `done` channel (a broadcast channel,
`srvTransIs`: closed, `errTransportClosing` from grpc's package fact; not ready, the default), then
`s.ctx.Err()` (`isContext`'s `"#HErr"`, at an unknown state: `nil` or a context error) and
`contextErr`'s spec.
-/
module

public import Spec.google_golang_org.grpc.serverTransportStream__streamContextErr
public import Spec.google_golang_org.grpc.contextErr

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

theorem grpc.serverTransportStream.streamContextErr.wp_proof
    (wp_contextErr : grpc.contextErr.spec (GF := GF) (hG := hG)) :
    grpc.serverTransportStream.streamContextErr.spec (GF := GF) (hG := hG) := by
  intro s t Svc Ps sc γ ci cd dq dq'
  wp_start as ⟨Hst, #Ht, Hctx, #Hci⟩
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, #Hetc, -⟩
  iunfold srvTransIs at Ht
  icases Ht with ⟨%dch, %γd, -, -, -, -, -, -, #Hdone, #Hbc, -, -⟩
  wp_auto
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, dch, γd
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hbc
      iapply blocking_rcv_implies_nonblocking
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
      iintro ⟨-, -⟩
      wp_auto
      iapply HΦ
      iframe
      isplitl []
      · ipureintro; left; exact ⟨_, rfl⟩
      ileft; ipureintro; rfl
    iapply BigAndL.bigAndL_nil.2
    itrivial
  · wp_auto
    ihave #Hcd : _root_.Perennial.context.isContextDef ci cd $$ [Hci]
    · iexact Hci
    unfold _root_.Perennial.context.isContextDef
    icases Hcd with ⟨-, -, #HErr, -⟩
    ispecialize HErr $$ %Broadcast.Unknown
    wp_apply HErr $$ [] as %err - Hce
    wp_apply wp_contextErr err $$ [Hce] as %e ⟨%he, #Hok, #Hm⟩
    · by_cases hn : err = interface.nil
      · ileft; ipureintro; exact hn
      · iright; simp only [hn, ite_false]; iexact Hce
    iapply HΦ
    iframe
    isplitl []
    · ipureintro; exact he.1
    iright
    isplitr
    · ipureintro; exact he.2
    iframe Hok
    icases Hm with ⟨%mm, %cc, %hc, #Hd, #Hc⟩
    iexists mm, cc
    iframe Hd Hc
    ipureintro
    simp only [google_golang_org.grpc.codes.OK]
    intro h
    exact hc (go.intoVal_inj h)

end proof

end EtcdGrove
end Perennial
