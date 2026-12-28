/-
The proof of `grpc.ClientConn.dialAddr` (`Spec/google_golang_org/grpc/ClientConn__dialAddr.lean`):
`context.WithTimeout` of the connection's context (`connCtxOk`: a deadline now), cancelled by the
`defer`; `networktype.Get` (no attributes: `""`, `false`), so `"tcp"`; the dial facts' nil dialer,
so `net.DialTimeout` with the address's update (`dial_rdl_au`: the dialer's end, `connFresh`, the
read deadline's token); the insecure credentials' `Info` and `ClientHandshake` (their bodies: the
connection itself); the preface written (`write_acc`, `Pc` of the preface); the read deadline set
(`deadline_au`); one byte read (`readFrameKind`, through `recvTokL`, `wireReadAcc_recvTokL`); the
deadline cleared. Each failure closes the connection (`close_au`) and returns a `connectionError`
whose `Error()` of the step's error is `dialErr_errStr`'s, `resErr_errStr`'s, `wireReadErr_errStr`'s
or `errMalformedFrame`'s (`errors.newVar`).
-/
module

public import Spec.google_golang_org.grpc.ClientConn__dialAddr
public import Spec.google_golang_org.grpc.ClientConn__getServerName
public import Spec.google_golang_org.grpc.readFrameKind
public import Spec.google_golang_org.grpc.internal.transport.networktype.Get
public import Net.Spec.net.DialTimeout
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Spec.net.Conn__SetReadDeadline
public import Perennial.Spec.context.WithTimeout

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
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [context.Assumptions]
variable [google_golang_org.grpc.credentials.insecure.Assumptions]
variable [π : NetProtoGS]

theorem grpc.ClientConn.dialAddr.wp_proof
    (wp_WithTimeout : context.WithTimeout.spec (GF := GF) (hG := hG))
    (wp_Get : networktype.Get.spec (GF := GF) (hG := hG))
    (wp_DialTimeout : net.DialTimeout.spec (GF := GF) (hG := hG))
    (wp_getServerName : grpc.ClientConn.getServerName.spec (GF := GF) (hG := hG))
    (wp_Write : net.Conn.Write.spec (GF := GF) (hG := hG))
    (wp_SetReadDeadline : net.Conn.SetReadDeadline.spec (GF := GF) (hG := hG))
    (wp_readFrameKind : grpc.readFrameKind.spec (GF := GF) (hG := hG))
    (wp_Close : net.Conn.Close.spec (GF := GF) (hG := hG)) :
    grpc.ClientConn.dialAddr.spec (GF := GF) (hG := hG) := by
  intro conn γ addrs ics dopts Ok addr Pc Ps
  wp_start as ⟨#Hcore, %Haddr, #Hap, #Hpre⟩
  ihave #Hc2 := Hcore
  iunfold grpcConnCore at Hc2
  icases Hc2 with ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #Ht, #Hpt, #Hau, #Hd,
    #Hrb, #Hctx, #Hcancel, #Hcsm, #Hkp, %Hics, #Hdopts, #Hpcs, #Hcreds, #Hpin, #Hbld, #HcsmOk,
    #HidleMu, #HmuInv, #Hlce, #HctxOk, #Hpkg, -⟩
  obtain ⟨-, -, hcreds, hbundle, hdialer, -⟩ := Hics
  ihave #Hgi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.grpcInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hgi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, #Hmf, -⟩
  iunfold connCtxOk at HctxOk
  icases HctxOk with ⟨%c0, %γc, %hc0, #Hisc, -⟩
  subst hc0
  obtain ⟨hattr, -⟩ := Haddr.2
  ihave #Hctxp : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hntp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal.transport.networktype $$ []
  · iPkgInit
  ihave #Hnet : isPkgInit (PROP := IProp GF) pkg_id.net $$ []
  · iPkgInit
  ihave #Hpoll : isPkgInit (PROP := IProp GF) pkg_id.internal.poll $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Hsys := net.errnoOk_of_poll $$ Hpoll
  ihave #Hni : net.isInit (GF := GF) $$ []
  · with_unfolding_all iapply isPkgInit_access (PROP := IProp GF) pkg_id.net $$ Hnet
  icases Hni with ⟨-, -, %ptm, #Het⟩
  ihave ⟨%xd, #Hed⟩ := _root_.Perennial.internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave #Hioi := io.isInit_access $$ Hio
  icases Hioi with ⟨-, -, -, -, HEOF, HUEOF, -⟩
  unfold errors.newVar
  icases HEOF with ⟨%x1, #Heof, -, -⟩
  icases HUEOF with ⟨%x2, #Hueof, -, -⟩
  ihave %Hok := addrTok_ok addr.Addr' $$ [Hap]
  · iapply addrProto_tok $$ Hap
  ihave #Hd2 := Hd
  iStructNamedPrefix Hd2 "d"
  iStructNamedPrefix dcopts "c"
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  (try wp_auto)
  wp_apply wp_WithTimeout c0 _ _ $$ [] as %cctx %γ' %ccancel %dl ⟨#Hccancel, #Hcctx, -⟩
  · iframe Hisc
  (try wp_auto)
  wp_apply (wp_Get addr)
  · ipureintro; exact hattr
  (try wp_auto)
  rw [show zero_val GoFunc = func.nil from rfl] at hdialer
  rw [hdialer]
  (try wp_auto)
  wp_apply wp_DialTimeout go!"tcp" net.tcpNet_tcp addr.Addr' _ _ _ iprop(True)
      (fun cn => iprop(connEnd (Gg := hG.goose_globalGS) cn false Pc Ps [] [] ∗
        connFresh (Gg := hG.goose_globalGS) cn false ∗
        rdlTok (Gg := hG.goose_globalGS) cn false false)) $$ []
    as %c %err (⟨%Herr, %cn, #Hc, ⟨Hend, Hfresh, Hrdl⟩⟩ | ⟨-, %x, %e, #Hx, #Herr, #He⟩)
  · iframe Het Hed
    isplitr
    · ipureintro; exact Hok
    isplit
    · itrivial
    · iapply dial_rdl_au addr.Addr' Pc Ps $$ Hap
  · -- dialed
    subst Herr
    unfold net.isConn
    icases Hc with ⟨%tc, %la, %ra, %Hct, #Hca⟩
    subst Hct
    obtain ⟨v, hvp, htc⟩ := hcreds
    (try wp_auto)
    rw [htc, hbundle]
    (try wp_auto)
    wp_method_call
    unfold google_golang_org.grpc.credentials.insecure.insecureTC.Info.impl
    (try wp_auto)
    wp_apply wp_getServerName conn γ addrs ics dopts Ok addr as %sn -
    · iexact Hcore
    (try wp_auto)
    wp_method_call
    unfold google_golang_org.grpc.credentials.insecure.insecureTC.ClientHandshake.impl
    (try wp_auto)
    iunfold connEnd at Hend
    icases Hend with ⟨Hsend, Hrecv⟩
    ihave #Hcis := sendTok_connIs cn false Pc [] $$ Hsend
    ihave HwP := writeP_init cn false Pc [] $$ Hsend
    ihave #HPc : □ Pc cn ([] ++ clientPrefaceBytes) $$ []
    · imodintro; rw [List.nil_append]; iapply Hpre
    ihave #Hacc := write_acc cn false Pc [] clientPrefaceBytes $$ HPc
    wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
    wp_apply wp_Write tc cn false addr.Addr' la ra sl clientPrefaceBytes (DFrac.own 1) _
        (writeP (Gg := hG.goose_globalGS) cn false Pc []) $$ [HwP Hsl]
      as %n %werr ⟨%w, %res, HwP, Hsl, %Hw, #HwE⟩
    · iframe Hca HwP Hed Hacc
      unfold clientPrefaceBytes
      iexact Hsl
    cases res with
    | some k =>
      -- the preface's write failed: "transport: failed to write client preface: " + err.Error()
      ihave #Hes := net.resErr_errStr _ _ _ _ _ _ _ $$ HwE
      iunfold net.errStr at Hes
      icases Hes with ⟨%ii, %hii, #Hem⟩
      ihave #Hm := Hem $$ Hsys
      subst hii
      iunfold _root_.Perennial.fmt.stringMethodSpec at Hm
      (try wp_auto)
      wp_apply wp_Close tc cn false addr.Addr' la ra (fun _ => iprop(True)) $$ [] as %cerr -
      · iframe Hca
        imod close_au cn false $$ Hcis with ⟨%st, %dd, Hst, Hdd, Hcl⟩
        imodintro
        iexists st, dd
        iframe Hst Hdd
        iintro %r %st' %d' %Hd Hst Hdd
        imod Hcl $$ %r %st' %d' %Hd Hst Hdd with -
        imodintro
        itrivial
      (try wp_auto)
      wp_apply Hm as %s
      (try wp_auto)
      wp_apply Hccancel
      (try wp_auto)
      iapply HΦ
      iright
      ipureintro
      exact ⟨rfl, rfl, _, rfl⟩
    | none =>
      obtain ⟨-, -, hw1, -⟩ := Hw
      have hw := hw1 rfl
      subst hw
      iunfold net.resErr at HwE
      icases HwE with %hwe
      subst hwe
      (try wp_auto)
      iunfold context.isContext at Hcctx
      iunfold context.isContextDef at Hcctx
      icases Hcctx with ⟨#HDeadline, -⟩
      wp_apply HDeadline as %tdl -
      (try wp_auto)
      wp_apply wp_SetReadDeadline tc cn false addr.Addr' la ra _
          (fun _ => iprop(∃ b, rdlTok (Gg := hG.goose_globalGS) cn false b)) $$ [Hrdl]
        as %e1 ⟨%r1, ⟨%b1, Hrdl⟩, -⟩
      · iframe Hca
        imod deadline_au cn false (W64 1) _ false $$ Hrdl with ⟨%st, Hst, Hcl⟩
        imodintro
        iexists st
        iframe Hst
        iintro %r %st' %Hd Hst
        imod Hcl $$ %r %st' %Hd Hst with ⟨-, Hrdl⟩
        imodintro
        iexists _
        iexact Hrdl
      (try wp_auto)
      ihave HrL : recvTokL (Gg := hG.goose_globalGS) cn false Ps ([] ++ []) $$ [Hrecv]
      · rw [show recvTokL (Gg := hG.goose_globalGS) cn false Ps ([] ++ []) =
            recvTokL (Gg := hG.goose_globalGS) cn false Ps [] from rfl]
        iapply recvTok_L $$ Hrecv
      ihave #Hracc := wireReadAcc_recvTokL (GF := GF) cn false Ps []
      wp_apply wp_readFrameKind tc cn false addr.Addr' la ra
          (fun got => recvTokL (Gg := hG.goose_globalGS) cn false Ps ([] ++ got)) iprop(True) _ _ _
          $$ [HrL]
        as %k %rerr (⟨%hre, HrL⟩ | ⟨%hre, HrL, #HrE, -⟩)
      · iframe Hca Hio Heof Hueof Hed Hracc
        rw [List.nil_append]
        iexact HrL
      · subst hre
        (try wp_auto)
        by_cases hk : k = frameSettings
        · subst hk
          (try wp_auto)
          wp_apply wp_SetReadDeadline tc cn false addr.Addr' la ra _
              (fun _ => iprop(∃ b, rdlTok (Gg := hG.goose_globalGS) cn false b)) $$ [Hrdl]
            as %e2 ⟨%r2, ⟨%b2, Hrdl⟩, -⟩
          · iframe Hca
            imod deadline_au cn false (W64 1) _ b1 $$ Hrdl with ⟨%st, Hst, Hcl⟩
            imodintro
            iexists st
            iframe Hst
            iintro %r %st' %Hd Hst
            imod Hcl $$ %r %st' %Hd Hst with ⟨-, Hrdl⟩
            imodintro
            iexists _
            iexact Hrdl
          (try wp_auto)
          wp_apply Hccancel
          (try wp_auto)
          iapply HΦ
          ileft
          isplitr
          · ipureintro; exact ⟨rfl, rfl⟩
          iexists cn
          isplitr
          · iexists tc, la, ra
            iframe Hca
            ipureintro; rfl
          iframe Hfresh
          isplitl [HwP]
          · unfold writeP
            rw [List.nil_append]
            iexact HwP
          isplitl [HrL]
          · rw [show settingsBytes = [] ++ [frameSettings] from rfl]
            iexact HrL
          iexists _
          iexact Hrdl
        · icases Hmf with ⟨%xm, #Hxm, #Hwm⟩
          have hk' : decide (k = W8 8) = false := decide_eq_false hk
          rw [hk']
          (try wp_auto)
          wp_apply wp_Close tc cn false addr.Addr' la ra (fun _ => iprop(True)) $$ [] as %cerr -
          · iframe Hca
            imod close_au cn false $$ Hcis with ⟨%st, %dd, Hst, Hdd, Hcl⟩
            imodintro
            iexists st, dd
            iframe Hst Hdd
            iintro %r %st' %d' %Hd Hst Hdd
            imod Hcl $$ %r %st' %d' %Hd Hst Hdd with -
            imodintro
            itrivial
          (try wp_auto)
          wp_apply Hwm
          (try wp_auto)
          wp_apply Hccancel
          (try wp_auto)
          iapply HΦ
          iright
          ipureintro
          exact ⟨rfl, rfl, _, rfl⟩
      · -- the read failed: "error reading server preface: " + err.Error()
        ihave #Hes := wireReadErr_errStr la ra _ _ _ rerr $$ [Hio Heof Hueof HrE]
        · iframe Hio Heof Hueof HrE
        iunfold net.errStr at Hes
        icases Hes with ⟨%ii, %hii, #Hem⟩
        ihave #Hm := Hem $$ Hsys
        subst hii
        iunfold _root_.Perennial.fmt.stringMethodSpec at Hm
        (try wp_auto)
        wp_apply wp_Close tc cn false addr.Addr' la ra (fun _ => iprop(True)) $$ [] as %cerr -
        · iframe Hca
          imod close_au cn false $$ Hcis with ⟨%st, %dd, Hst, Hdd, Hcl⟩
          imodintro
          iexists st, dd
          iframe Hst Hdd
          iintro %r %st' %d' %Hd Hst Hdd
          imod Hcl $$ %r %st' %d' %Hd Hst Hdd with -
          imodintro
          itrivial
        (try wp_auto)
        wp_apply Hm as %s
        (try wp_auto)
        wp_apply Hccancel
        (try wp_auto)
        iapply HΦ
        iright
        ipureintro
        exact ⟨rfl, rfl, _, rfl⟩
  · -- the dial failed: "transport: Error while dialing: " + err.Error()
    ihave #Hes := dialErr_errStr x e err _ _ $$ [Hnet Het Hed Hx Herr He]
    · iframe Hnet Het Hed Hx Herr He
    iunfold net.errStr at Hes
    icases Hes with ⟨%ii, %hii, #Hem⟩
    ihave #Hm := Hem $$ Hsys
    subst hii
    iunfold _root_.Perennial.fmt.stringMethodSpec at Hm
    (try wp_auto)
    wp_apply Hm as %s
    (try wp_auto)
    wp_apply Hccancel
    (try wp_auto)
    iapply HΦ
    iright
    ipureintro
    exact ⟨rfl, rfl, _, rfl⟩

end proof

end EtcdGrove
end Perennial
