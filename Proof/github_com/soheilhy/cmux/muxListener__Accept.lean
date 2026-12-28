/-
The proof of `muxListener.Accept`: a connection from the channel; its error once it is closed and drained, or the mux
closed.
-/
module

public import Spec.github_com.soheilhy.cmux.muxListener__Accept
public import Proof.github_com.soheilhy.cmux.Connc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- `ErrListenerClosed` (a string type) is an error of a listener, neither a timeout nor temporary. -/
theorem cmux.netErrOk_listenerClosed (s : cmux.errListenerClosed) :
    ⊢ netErrOk (GF := GF) (interface.mkOk cmux.errListenerClosed.ty #s) := by
  unfold netErrOk
  iexists ⟨cmux.errListenerClosed.ty, #s⟩
  isplit
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii T h ht
    cases h
    exfalso
    unfold cmux.errListenerClosed.ty at ht
    cases ht
  isplit
  · simp only [interface.mkOk, fmtErrorOk]
    isplit
    · ipureintro
      constructor
      · method_set cmux.errListenerClosed.ty go!"Format"
      · method_set cmux.errListenerClosed.ty go!"Error"
    rw [fmt.stringMethodSpec_unfold]
    iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    iapply HΦ
  isplit
  · unfold boolMethodOk
    iright
    iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    iapply HΦ
  isplit
  · unfold boolMethodOk
    iright
    iintro !> %Φ HΦ
    wp_method_call
    wp_auto
    iapply HΦ
  iintro %h
  exfalso
  unfold cmux.errListenerClosed.ty net.OpError.ty at h
  cases h

theorem cmux.muxListener.Accept.wp_proof :
    cmux.muxListener.Accept.spec (GF := GF) (hG := hG) := by
  intro v γ γs γc C γd
  wp_start as ⟨#Hc, #Hd⟩
  ihave #Hinit := github_com.soheilhy.cmux.cmuxInit_of_isPkgInit $$ Hpkg
  iunfold github_com.soheilhy.cmux.cmuxInit at Hinit
  icases Hinit with ⟨#Hlc, #Hsc, -⟩
  icases netErrOk_newVar _ _ $$ Hsc with ⟨%es, #Hes, #Hesok⟩
  wp_auto_lc 2
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists GoInterface, inferInstance, inferInstance, inferInstance, inferInstance, v.connc', γ
    isplit
    · ipureintro; rfl
    isplit
    · iunfold cmux.isConnc at Hc
      icases Hc with ⟨Hch, -⟩
      iexact Hch
    iapply cmux.connc_recv_au _ γ γs γc C $$ Hlc1 Hc
    isplit
    · iintro %c HC
      wp_auto
      iapply HΦ
      ileft
      iframe HC
      ipureintro; rfl
    · wp_auto
      iapply HΦ
      iright
      iapply cmux.netErrOk_listenerClosed
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, v.donec', γd
    isplit
    · ipureintro; rfl
    isplit
    · iapply ownBroadcastChan_is_chan $$ Hd
    iapply broadcast_chan_receive $$ Hd
    iintro -
    wp_auto
    iapply HΦ
    iright; iexact Hesok
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial
