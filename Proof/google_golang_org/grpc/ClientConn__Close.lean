/-
The proof of `grpc.ClientConn.Close` (`Spec/google_golang_org/grpc/ClientConn__Close.lean`; #102 item 12,
2026-12-22), over the model's body (`models/grpc/clientconn.go`): under `cc.idleMu` and `cc.mu`, `Close`
takes the map of open streams out of `cc.mu`'s write side (`connMuW`), persists the field `cc.streams` at
`nil` (`grpcConnClosedRaw`: closed for good) and sets both halves of `γ.wrap` to `nil`, as `enterIdleMode`
does; it then closes the resolver wrapper, and each stream of the map it now owns by the stream's own
contract (`streamCloseOk`). On a connection already closed, `cc.streams` reads `nil` and it returns
`ErrClientConnClosing`.
-/
module

public import Spec.google_golang_org.grpc.ClientConn__Close
public import Spec.google_golang_org.grpc.ccResolverWrapper__close
public import Spec.google_golang_org.grpc.connectivityStateManager__updateState
public import Spec.google_golang_org.grpc.transportFailure
public import Proof.google_golang_org.grpc.InvGrpcCliConn
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Proof.sync.RWMutexGuard

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

open google_golang_org.grpc (ClientConn)

theorem grpc.ClientConn.Close.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_RWLock : sync.rwmutex.RWMutex.Lock.spec (GF := GF) (hG := hG))
    (wp_RWUnlock : sync.rwmutex.RWMutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_updateState : grpc.connectivityStateManager.updateState.spec (GF := GF) (hG := hG))
    (wp_close : grpc.ccResolverWrapper.close.spec (GF := GF) (hG := hG))
    (wp_transportFailure : grpc.transportFailure.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.Close.spec (GF := GF) (hG := hG) := by
  intro conn addrs ics dopts Ok
  wp_start as #Hconn
  iunfold grpcConn at Hconn
  icases Hconn with ⟨%γ, #Hcore, #Hfresh⟩
  iunfold grpcConnCore at Hcore
  icases Hcore with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%x0, #Hecc, #Hecf⟩,
    ⟨%e0, #Hcce, -⟩, -⟩
  iunfold connCtxOk at HctxOk
  icases HctxOk with ⟨%cc, %γc, -, -, #Hcs⟩
  iunfold context.cancelSpec at Hcs
  (try wp_auto)
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases HidleMu with ⟨%γHidleMu, #HidleMu⟩
  wp_apply wp_Lock $$ [$HidleMu] as ⟨HidleLk, HI⟩
  iunfold connIdleInv at HI
  icases HI with ⟨%rw0, Hw0, HIarm⟩
  (try wp_auto)
  iunfold connMuInv at HmuInv
  icases HmuInv with ⟨#Hguard, #HmuI, #Hrd⟩
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Lock_guard_of wp_RWLock) $$ [$Hguard] as ⟨HmuLk, Hsc⟩
  imod cliConnMu_take γ conn addrs $$ HmuI Hsc with Hw
  iunfold connMuW at Hw
  icases Hw with ⟨%rw, %idle, %n, >Hrw, >Hidle, >Hn, >Hwrap, >%Hidle_rw, Hrwok, Hstr⟩
  icases Hstr with (⟨%sm, %M, >Hsm, >%Hsnn, >HM, Hcl⟩ | ⟨Hclosed, >%Hrwn, Hfd⟩)
  rotate_left
  · -- closed already: `cc.streams` is `nil`
    iunfold grpcConnClosedRaw at Hclosed
    imod Hclosed
    icases Hclosed with #Hclosed
    (try wp_auto)
    imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap Hrwok Hfd] with Hsc
    · inext
      iunfold connMuW
      iexists rw, idle, n
      iframe
      isplitr
      · ipureintro; exact Hidle_rw
      iright
      iframe Hfd
      isplitr
      · iunfold grpcConnClosedRaw; iexact Hclosed
      ipureintro; exact Hrwn
    wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
    (try wp_auto)
    wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HIarm]
    · inext
      iunfold connIdleInv
      iexists rw0
      iframe
    (try wp_auto)
    wp_bind (App (Val #cancel) (Val #()))
    iapply Hcs
    · itrivial
    inext
    iintro -
    (try wp_auto)
    iapply HΦ
    isplitl
    · iunfold grpcConnClosed; iunfold grpcConnClosedRaw; iexact Hclosed
    iright
    iexact Hcce
  (try wp_auto)
  wp_if_destruct
  · exfalso; exact Hsnn rfl
  (try wp_auto)
  -- closed for good: the field `streams` persists at `nil`, both halves of `γ.wrap` go to `nil`
  icombine Hw0 Hwrap gives %Hag
  obtain ⟨-, hrw0⟩ := Hag
  subst hrw0
  imod dghostVar_update_halves null γ.wrap _ _ $$ Hw0 Hwrap with ⟨Hw0, Hwrap⟩
  ipersist Hsm
  ihave #Hraw : grpcConnClosed (GF := GF) conn $$ []
  · iunfold grpcConnClosed; iunfold grpcConnClosedRaw
    rw [show (zero_val GoMap : GoMap) = map.nil from rfl]
    iexact Hsm
  wp_apply wp_updateState $$ [$HcsmOk]
  (try wp_auto)
  imod cliConnMu_give γ conn addrs $$ HmuI [Hrw Hidle Hn Hwrap] with Hsc
  · inext
    iunfold connMuW
    iexists null, idle, n
    iframe
    isplitr
    · ipureintro; intro _; rfl
    isplitr
    · ileft; ipureintro; rfl
    iright
    isplitr
    · iunfold grpcConnClosed at Hraw; iexact Hraw
    isplitr
    · ipureintro; rfl
    iexact Hfresh
  wp_apply (_root_.Perennial.sync.RWMutex.wp_Unlock_guard_of wp_RWUnlock) $$ [$HmuLk $Hsc]
  (try wp_auto)
  wp_apply wp_close _ conn addrs S $$ [$HIarm] as ⟨HS, -⟩
  (try wp_auto)
  wp_apply wp_Unlock $$ [$HidleMu $HidleLk Hw0 HS]
  · inext
    iunfold connIdleInv
    iexists null
    iframe
    ileft
    iframe
    ipureintro; rfl
  (try wp_auto)
  haveI : ∀ k : Loc, Persistent (streamCloseOk (GF := GF) k) := fun k => by
    unfold streamCloseOk; infer_instance
  icases Hcl with #Hcl
  -- the streams, each closed with a transport failure
  ihave #Hmsg : (_root_.Perennial.go_etcd_io.etcd.cache.v3.errorMsgIs
      ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x0⟩
      go!"grpc: the connection is closing" : IProp GF) $$ []
  · unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.errorMsgIs
    iintro !> %Φ' HΦ'
    rw [method_unfold]
    wp_auto
    iexact HΦ'
  iunfold _root_.Perennial.go_etcd_io.etcd.cache.v3.errorMsgIs at Hmsg
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (fun (_ : List Loc) (_ : Int) => iprop(∃ v : Loc, s_ptr ↦ v))
    _ _ _ sm M (DFrac.own 1) $$ HM
  iintro %keys %Hkeys
  isplitl [s]
  · iexists _; iexact s
  isplitr
  · imodintro
    iintro %i %k %u %Hk ⟨%v, s⟩
    ihave #Hk : streamCloseOk k $$ []
    · iapply (BigSepM.bigSepM_lookup (i := k) (x := u) Hk.2) $$ Hcl
    iunfold streamCloseOk at Hk
    wp_auto
    wp_bind (App (Val #(methods _ go!"Error" _)) _)
    iapply Hmsg
    inext
    wp_auto
    wp_apply wp_transportFailure as %st ⟨%c, #Hst, %Hc⟩
    (try wp_auto)
    have hc0 : c ≠ W32 0 := fun h => Hc (by subst h; rfl)
    wp_apply status.Status.Err.wp_proofRo st c _ hc0 $$ Hst as %e ⟨%ei, %He, #Hg⟩
    (try wp_auto)
    rw [show (map.nil : GoMap) = zero_val GoMap from rfl]
    wp_apply Hk $$ %e %st []
    · iexists ei, c, _
      iframe #
      ipureintro; exact ⟨He, Hc⟩
    (try wp_auto)
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    iexists _; iexact s
  iintro - -
  wp_auto
  wp_bind (App (Val #cancel) (Val #()))
  iapply Hcs
  · itrivial
  inext
  iintro -
  (try wp_auto)
  iapply HΦ
  isplitl
  · iexact Hraw
  ileft
  ipureintro; rfl

end proof

end EtcdGrove
end Perennial
