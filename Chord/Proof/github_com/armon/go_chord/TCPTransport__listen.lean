/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.listen.spec`: the accept loop keeps the listener's state (`netLis l a
true`) as its invariant. Each `AcceptTCP` (`net.TCPListener.AcceptTCP.spec`, H5) either fails,
leaving the listener as it was (the loop logs the error and continues while `shutdown` is 0, and
returns otherwise), or takes a connection dialed to `a`, whose acceptor's end `a`'s protocol gives
(`accept_au`: `connEnd` for `repProto`/`reqProto`); the connection is set up, put in `inbound` under
the write lock, and handed to a new `handleConn` thread with a fresh thread token (`wp_fork_tok`).
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__listen
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__setupConn
public import Chord.Spec.github_com.armon.go_chord.TCPTransport__handleConn
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Chord.Proof.github_com.armon.go_chord.Defs
public import Net.Spec.net.TCPListener__AcceptTCP
public import Perennial.Spec.fmt.Printf
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Proof.sync.Results
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem TCPTransport.listen.wp_proof
    (wp_AcceptTCP : net.TCPListener.AcceptTCP.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_Printf : fmt.Printf.spec (GF := GF) (hG := hG))
    (wp_setupConn : TCPTransport.setupConn.spec (GF := GF) (hG := hG))
    (wp_handleConn : TCPTransport.handleConn.spec (GF := GF) (hG := hG)) :
    TCPTransport.listen.spec (GF := GF) (hG := hG) := by
  intro ok t sock l x a
  wp_start as ⟨#Htcp, #Hsock, #Hlis, Hl, #Hla, #Hap⟩
  ihave #Htcp' : isTCP ok t $$ [Htcp]
  · iexact Htcp
  iunfold isTCP at Htcp'
  icases Htcp' with ⟨#Hout, #Hin⟩
  ihave #Hout' : isTCPOut ok t $$ [Hout]
  · iexact Hout
  iunfold isTCPOut at Hout'
  icases Hout' with ⟨%sock', %tmo, %mi, -, -, -, #Hshut, -, -, -⟩
  ihave #Hin' : isTCPIn ok t $$ [Hin]
  · iexact Hin
  iunfold isTCPIn at Hin'
  icases Hin' with ⟨%lm, %im, #Hlm, #Him, #Hrw⟩
  iunfold rwPool at Hrw
  icases Hrw with ⟨#Hguard, -⟩
  ihave %Hok : ⌜addrOk a = true⌝ $$ []
  · unfold netLisAt; icases Hla with ⟨-, %h⟩; ipureintro; exact h
  ihave #Hon := netLisAt_on _ l a $$ Hla
  ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
  · iPkgInit
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Hpn := net.lisAt_net _ _ _ $$ Hlis
  ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ [Hpn]
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsc
  (try wp_auto)
  wp_for
  wp_apply (wp_AcceptTCP sock l x a
    (fun _ => netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true)
    (fun _ cn => iprop(netLis (extLocalGS netExt (L := hG.goose_localGS)) l a true ∗
      connEnd (Gg := hG.goose_globalGS) cn true (repProto (Gg := hG.goose_globalGS) ok) (reqProto ok)
        [] []))) $$ [Hl] as %c %err H
  · iframe Hlis Hon
    isplit
    · iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      iexists true
      isplitl [Hl]
      · iexact Hl
      iintro Hl
      imod Hmask
      imodintro
      iexact Hl
    · iintro %a' %ha'
      have e : a = a' := (lisAccepts_addrOk Hok).mp ha'.2
      subst e
      iunfold chordAddr at Hap
      imod accept_au a (reqProto ok) (repProto (Gg := hG.goose_globalGS) ok)
        (extLocalGS netExt (L := hG.goose_localGS)) l true $$ Hap Hl
        with ⟨%o', %S, Hl, Hp, Hk⟩
      imodintro
      iexists o', S
      iframe Hl Hp
      icases Hk with ⟨-, Hk⟩
      iintro %ho %cn %hcS Hl Hp #Hcat
      imod Hk $$ %ho %cn %hcS Hl Hp Hcat with ⟨Hl, Hc, -⟩
      imodintro
      iframe Hl Hc
  icases H with (⟨%Herr, %cn, %a', %la', %ra', %ha', #Hc, Hl, Hend⟩ | ⟨%Hc0, %k, Hl, #Herr⟩)
  · subst Herr
    have e : a = a' := (lisAccepts_addrOk Hok).mp ha'.2
    subst e
    iunfold connEnd at Hend
    icases Hend with ⟨Hsend, Hrecv⟩
    ihave #Hci := sendTok_connIs $$ Hsend
    wp_auto
    wp_apply (wp_setupConn t c cn true a la' ra')
    · iframe Hc Hci
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Lock_guard $$ [] as ⟨Hlk, HP⟩
    · iframe Hguard
    iunfold tcpLockP at HP
    icases HP with ⟨%mv, %iv, Hm, Hi, HE, %Hkeys⟩
    (try wp_auto)
    wp_apply (wp_mapInsert (go.GoType.PointerType net.TCPConn.ty) im iv c _) $$ Hi as Hi
    (try wp_auto)
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [Hlk Hm Hi HE]
    · iframe Hlk
      inext
      iunfold tcpLockP
      iexists mv, _
      iframe Hm Hi HE
      ipureintro; exact Hkeys
    (try wp_auto)
    wp_bind (Fork _)
    iapply wp_fork_tok
    inext
    iintro Htok
    isplitl [Hsend Hrecv Htok]
    · wp_apply (wp_handleConn ok t c cn a la' ra') $$ [Hsend Hrecv Htok] as Htok
      · iframe Hout Hin Hc Htok
        iunfold connEnd
        iframe Hsend Hrecv
      iframe Htok
      ipureintro; exact isPanic_intoVal _
    (try wp_auto)
    wp_for_post
    iframe
  · subst Hc0
    ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ Herr
    obtain ⟨pe, rfl⟩ := Hne.2 (by intro h; cases h)
    icases resErr_errOk k _ _ _ _ _ _ net.edTyped_none $$ [Herr Hsys] with ⟨-, #Hrok⟩
    · iframe Herr Hsys
    wp_auto
    wp_apply wp_LoadInt32
    iinv Hshut with ⟨%sx, >Hx⟩ Hcl
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists sx
    iframe Hx
    iintro Hx
    imod Hmask
    imod Hcl $$ [Hx] with -
    · inext; iexists sx; iexact Hx
    imodintro
    (try wp_auto)
    wp_if_destruct
    · wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe]
      isplitr
      · ipureintro; rfl
      iintro %esl ⟨Hesl, -⟩
      wp_apply (wp_Printf _ _ [interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe] (DFrac.own 1)) $$ [Hesl] as %n %e2 -
      · iframe Hesl
        iapply (errOk_argsOk_s_method _ (by decide) _) $$ Hrok
      (try wp_auto)
      wp_for_post
      iframe
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      itrivial

end proof

end github_com.armon.go_chord

end Perennial
