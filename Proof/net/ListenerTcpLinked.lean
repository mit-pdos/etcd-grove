/-
**The `*net.TCPListener` meets the listener contract** (`Proof/net/ListenerOk.lean`): an open listener
(`netListenerOpenOn`, what `net.Listen` gives) at `la`, whose addresses' protocols are set, gives the right to serve it
(`lisServe`, its connections `tcpAccepted`) and the fact any thread closes it with (`lisClosable`):
`netListenerOpenOn_lisServe`. Below it: an operation's error is `netErrOk` (`resErr_netErrOk`), a `*net.TCPAddr` is
`netAddrOk` (`netAddr_netAddrOk`), a `*net.TCPConn` has the methods of a connection (`connAt_connOk`).

The read deadline's ghost state is shared (`rdlShared`): a server sets the read deadline from one goroutine while
another reads, so the end's exclusive `rdlTok` is in an invariant (and with it what `rdlTok` alone gives, that a read
does not time out: the servers do not use it).

A linking module (`CLAUDE.md`, "Import tiers"): it composes the net package's results (`Net/Proof/net`).
-/
module

public import Proof.net.ListenerOk
public import Net.Proof.net.AtAddr
public import Net.Proof.net.ConnIo
public import Net.Proof.net.OpErrorMsg
public import Net.Proof.net.OpError__Timeout
public import Net.Proof.net.OpError__Temporary
public import Net.Proof.net.TCPAddr__String
public import Net.Proof.net.Conn__Read
public import Net.Proof.net.Conn__Write
public import Net.Proof.net.Conn__Close
public import Net.Proof.net.Conn__SetDeadline
public import Net.Proof.net.Conn__SetReadDeadline
public import Net.Proof.net.Conn__SetWriteDeadline
public import Net.Proof.net.Conn__LocalAddr
public import Net.Proof.net.Conn__RemoteAddr
public import Net.Proof.net.TCPConn__CloseWrite
public import Net.Proof.net.TCPListener__Addr
public import Net.Proof.net.Listener__Accept
public import Net.Proof.net.Listener__Close

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- The method set's entry for `m`, decided from goose's fact about the type. -/
macro "method_set" t:term:max m:term:max : tactic => `(tactic| (
  have h := go.MethodSetIs.method_set_is (t := $t) $m
  simp only [go.methodSetLookup] at h
  first | simpa using h | simpa [noArgStringSig] using h))

section rdl
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [π : NetProtoGS]

set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- The namespace of an accepted connection's shared read-deadline state. -/
def rdlN (cn : Nat) : Namespace := (nroot.@"net_accepted_rdl").@cn

theorem rdlN_regN (cn : Nat) : (↑(rdlN cn) : CoPset) ⊆ ⊤ \ ↑regN :=
  sub_ndot_mask nroot "net_accepted_rdl" "netproto_reg" cn (by decide)

/-- The read deadline of the acceptor's end of `cn`, set by any thread. -/
def rdlShared (cn : Nat) : IProp GF :=
  iprop(∃ γ, connElem (Gg := hG.goose_globalGS) cn γ ∗ regCtx (Gg := hG.goose_globalGS) ∗
    inv (rdlN cn) (∃ b : Bool, ghostVar (γ.d true) (1 : Qp).half b))

instance rdlShared_persistent (cn : Nat) : Persistent (rdlShared (hG := hG) cn) := by
  unfold rdlShared; infer_instance

theorem rdlShared_alloc (E : CoPset) (cn : Nat) (b : Bool) :
    rdlTok (Gg := hG.goose_globalGS) cn true b ⊢ |={E}=> rdlShared (hG := hG) cn := by
  unfold rdlTok rdlShared
  iintro ⟨%γ, #He, #Hreg, Hb⟩
  imod inv_alloc (rdlN cn) E iprop(∃ b : Bool, ghostVar (γ.d true) (1 : Qp).half b) $$ [Hb] with #Hinv
  · inext; iexists b; iexact Hb
  imodintro
  iexists γ
  iframe He Hreg Hinv

/-- `deadline_au` with the read deadline shared. -/
theorem deadline_shared_au (cn : Nat) (k : w64) (set : Bool) :
    rdlShared (hG := hG) cn ⊢
      |={⊤,∅}=> ∃ st, netEnd (NG (Gg := hG.goose_globalGS)) cn true st ∗
        ∀ res st', ⌜DeadlineOutcome st k set res st'⌝ -∗ netEnd (NG (Gg := hG.goose_globalGS)) cn true st' ={∅,⊤}=∗
          True := by
  unfold rdlShared
  iintro ⟨%γ, #He, #Hreg, #Hinv⟩
  imod reg_open_full cn γ true true $$ Hreg He
    with ⟨%st, %d, %W, %R, %x, %c, Hend, Hdir, HwQ, Hr, Hrd, Hx, Hcc, %Hok, Hcl⟩
  imod inv_acc (rdlN_regN cn) $$ Hinv with ⟨Hb, Hcli⟩
  icases Hb with ⟨%b, >Hb⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists st
  iframe Hend
  iintro %res %st' %Hc Hend
  imod Hmask
  imod ghostVar_update_halves st'.rdl (γ.d true) _ _ $$ Hb Hrd with ⟨Hb, Hrd⟩
  imod Hcli $$ [Hb] with -
  · inext; iexists _; iexact Hb
  have hp : DirOk d W R ∧ (1 ≤ x → d.dead) ∧ (1 ≤ c → st'.closed = true) :=
    ⟨Hok.1, Hok.2.1, fun h => (deadlineOutcome_closed Hc).trans (Hok.2.2 h)⟩
  imod Hcl $$ Hend Hdir HwQ Hr Hrd Hx Hcc %hp with -
  imodintro
  itrivial

end rdl

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem' : net.Assumptions]
variable [π : NetProtoGS]

set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- A failure's `*OpError` meets `netErrOk`. -/
theorem resErr_netErrOk (k : NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface) (hed : net.edTyped ed) :
    syscall.errnoOk (GF := GF) ∗ net.resErr (some k) op src addr ed nm err ⊢ netErrOk (GF := GF) err := by
  iintro ⟨#Hsys, #HE⟩
  ihave #Hs := net.resErr_errStr _ _ _ _ _ _ _ $$ HE
  iunfold net.resErr at HE
  icases HE with ⟨%e, #Hop, #Hk, -, #Hsrc, #Haddr⟩
  ihave #Hown := net.kindErr_netOwnErr _ _ _ _ hed $$ Hk
  icases net.opErr_opErrOk _ _ _ _ _ $$ [$Hop $Hown $Hsrc $Haddr] with ⟨%pe, %v, %Herr, #Hpe, #Hok⟩
  subst Herr
  unfold netErrOk
  iexists ⟨go.GoType.PointerType net.OpError.ty, #pe⟩
  isplitr
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii T h _
    cases h
    exact ⟨pe, rfl⟩
  isplitr
  · simp only [interface.mkOk, fmtErrorOk]
    isplitr
    · ipureintro
      constructor
      · method_set (go.GoType.PointerType net.OpError.ty) go!"Format"
      · method_set (go.GoType.PointerType net.OpError.ty) go!"Error"
    iunfold net.errStr at Hs
    icases Hs with ⟨%ii, %h, #Hs⟩
    cases h
    iapply Hs $$ Hsys
  isplitr
  · unfold boolMethodOk
    iright
    iintro !> %Φ HΦ
    iapply net.OpError.Timeout.wp_proof pe v $$ [$Hpe $Hok]
    iintro !> %b -
    iapply HΦ
  isplitr
  · unfold boolMethodOk
    iright
    iintro !> %Φ HΦ
    iapply net.OpError.Temporary.wp_proof pe v $$ [$Hpe $Hok]
    iintro !> %b -
    iapply HΦ
  iintro -
  iexists pe, v
  iframe Hpe
  ipureintro; rfl

theorem resErr_netErrOrNil (res : Option NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface) (hed : net.edTyped ed) :
    syscall.errnoOk (GF := GF) ∗ net.resErr res op src addr ed nm err ⊢ netErrOrNil (GF := GF) err := by
  iintro ⟨#Hsys, #HE⟩
  unfold netErrOrNil
  cases res with
  | none => ileft; iunfold net.resErr at HE; iexact HE
  | some k => iright; iapply resErr_netErrOk k op src addr ed nm err hed $$ [$Hsys $HE]

/-- `io.EOF` meets `netErrOk`. -/
theorem eof_netErrOk (eof : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr io.EOF ↦□ eof ⊢ netErrOk (GF := GF) eof := by
  iintro ⟨#Hio, #He⟩
  ihave #Hv := io.eof_of_init $$ Hio
  iunfold errors.newVar at Hv
  icases Hv with ⟨%x, #Hx, -, #Hwp⟩
  icombine He Hx gives %Heq
  subst Heq
  unfold netErrOk
  iexists ⟨go.GoType.PointerType errors.errorString.ty, #x⟩
  isplitr
  · ipureintro
    refine ⟨rfl, ?_⟩
    intro ii T h _
    cases h
    exact ⟨x, rfl⟩
  isplitr
  · simp only [interface.mkOk, fmtErrorOk]
    isplitr
    · ipureintro
      constructor
      · method_set (go.GoType.PointerType errors.errorString.ty) go!"Format"
      · method_set (go.GoType.PointerType errors.errorString.ty) go!"Error"
    rw [fmt.stringMethodSpec_unfold]
    iintro !> %Φ HΦ
    iapply Hwp
    inext
    iapply HΦ
  isplitr
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType errors.errorString.ty) go!"Timeout"
  isplitr
  · unfold boolMethodOk; ileft; ipureintro
    method_set (go.GoType.PointerType errors.errorString.ty) go!"Temporary"
  iintro %h
  exfalso
  unfold errors.errorString.ty net.OpError.ty at h
  cases h

/-- `a.Network()` on a `*TCPAddr`: `"tcp"`. -/
theorem wp_TCPAddr_Network (p : Loc) (Φ : val → IProp GF) :
    ▷ Φ #(go!"tcp") -∗
    WP (App (Val #(methods (go.GoType.PointerType net.TCPAddr.ty) go!"Network" #p)) (Val #())) {{ Φ }} := by
  iintro HΦ
  wp_method_call
  unfold net.TCPAddr.Network.impl
  wp_auto
  iapply HΦ

theorem netAddr_netAddrOk (x : GoInterface) : net.netAddr (GF := GF) x ⊢ netAddrOk (GF := GF) x := by
  unfold net.netAddr netAddrOk
  iintro ⟨%p, %v, %h, -⟩
  subst h
  iexists ⟨go.GoType.PointerType net.TCPAddr.ty, #p⟩
  isplitr
  · ipureintro
    refine ⟨rfl, ?_, ?_, ?_⟩
    · method_set (go.GoType.PointerType net.TCPAddr.ty) go!"Format"
    · method_set (go.GoType.PointerType net.TCPAddr.ty) go!"Error"
    · method_set (go.GoType.PointerType net.TCPAddr.ty) go!"String"
  isplitr
  · rw [fmt.stringMethodSpec_unfold]
    iintro !> %Φ HΦ
    iapply net.TCPAddr.String.wp_proof p $$ []
    · itrivial
    iintro !> %s -
    iapply HΦ
  · rw [fmt.stringMethodSpec_unfold]
    iintro !> %Φ HΦ
    iapply wp_TCPAddr_Network
    inext
    iapply HΦ

/-- **A `*net.TCPConn` that is the acceptor's end of `cn` has the methods of a connection**, its reader's state
`recvTokL`. -/
theorem connAt_connOk (t : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface) (P Q : Proto GF) :
    net.connAt (GF := GF) t cn true a la ra ∗ connIs (Gg := hG.goose_globalGS) cn ∗ rdlShared (hG := hG) cn ⊢
      connOk ⟨go.GoType.PointerType net.TCPConn.ty, #t⟩ cn P Q
        (recvTokL (Gg := hG.goose_globalGS) cn true P) := by
  iintro ⟨#Hc, #His, #Hrdl⟩
  ihave #Hpoll := net.connAt_poll _ _ _ _ _ _ $$ Hc
  ihave #Hio := net.connAt_io _ _ _ _ _ _ $$ Hc
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  ihave ⟨%xd, #Hed⟩ := _root_.Perennial.internal.poll.errDeadlineExceeded_of_pkgInit $$ Hpoll
  ihave %hed := net.edTyped_of_poll _ $$ [$Hpoll $Hed]
  ihave ⟨%eof, #Heof⟩ : (∃ eof : GoInterface, globalAddr io.EOF ↦□ eof) $$ []
  · ihave #Hv := io.eof_of_init $$ Hio
    iunfold errors.newVar at Hv
    icases Hv with ⟨%x, #Hx, -⟩
    iexists _; iexact Hx
  ihave #Haddrs : (net.netAddr (GF := GF) la ∗ net.netAddr (GF := GF) ra) $$ []
  · iunfold net.connAt at Hc
    icases Hc with ⟨%nw, -, -, #Hla, #Hra, -⟩
    iframe Hla Hra
  icases Haddrs with ⟨#Hla, #Hra⟩
  unfold connOk
  isplitr
  · -- Read
    unfold connReadOk
    iintro !> %R %p %xs !> %Φ ⟨%hpos, HP, Hp⟩ HΦ
    ihave %Hlen := ownSlice_len _ _ _ $$ Hp
    have hpl : p.len.toNat = xs.length := by rw [Hlen.1]; word
    iapply net.Conn.Read.wp_proof t cn true a la ra p xs eof _
      (fun r => iprop(recvTokL (Gg := hG.goose_globalGS) cn true P (R ++ r.got) ∗
        ⌜r.got.length ≤ p.len.toNat ∧ (r = .bytes [] → p.len.toNat = 0)⌝)) $$ [HP Hp]
    · iframe Hio Hpoll Hc Hp Heof Hed
      imod read_au cn true P R p.len.toNat $$ HP with ⟨%st, %d, HE, HD, Hcl⟩
      imodintro
      iexists st, d
      iframe HE HD
      iintro %r %d' %Hrd HE HD
      imod Hcl $$ %r %d' %Hrd HE HD with ⟨HP, -⟩
      imodintro
      iframe HP
      ipureintro
      exact readOutcome_got_le Hrd
    iintro !> %k %err ⟨%r, %bs', ⟨HP, %Hrl⟩, Hp, %Hout, HE⟩
    iapply HΦ
    rw [hpl] at Hrl
    cases r with
    | bytes bs =>
      obtain ⟨hk, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      simp only [ReadRes.got] at Hrl
      isimp only [ReadRes.got] at HP
      have hb1 : bs ≠ [] := by
        intro h; subst h
        have := Hrl.2 rfl; omega
      have hb2 : 1 ≤ bs.length := by
        rcases bs with _ | ⟨b, bs⟩
        · exact absurd rfl hb1
        · simp
      iexists bs
      rw [List.take_of_length_le Hrl.1]
      iframe Hp HP
      isplitr
      · ipureintro
        refine ⟨?_, Hrl.1⟩
        rw [Nat.min_eq_right Hrl.1] at hk
        have : sint.nat k = (sint.Z k).toNat := rfl
        omega
      ileft; ipureintro; exact ⟨rfl, hb1⟩
    | eof =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      isimp only [ReadRes.got, List.append_nil] at HP
      iexists []
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe Hp HP
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright
      isplitr
      · ipureintro; trivial
      iapply eof_netErrOk $$ [$Hio $Heof]
    | err e =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with #HE
      isimp only [ReadRes.got, List.append_nil] at HP
      iexists []
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe Hp HP
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright
      isplitr
      · ipureintro; trivial
      iapply resErr_netErrOk _ _ _ _ _ _ _ hed $$ [$Hsys $HE]
  isplitr
  · -- what was read
    unfold connReadLaw
    iintro !> %R HR
    icases recvTokL_sentLb _ _ _ _ $$ HR with ⟨HR, #Hlb⟩
    icases recvTokL_proto _ _ _ _ $$ HR with ⟨HR, HP⟩
    isimp only [Bool.not_true] at Hlb
    iframe HR HP
    iexact Hlb
  isplitr
  · -- Write
    unfold connWriteOk
    iintro !> %W %p %dq %xs !> %Φ ⟨HS, Hp, #HQ⟩ HΦ
    iapply net.Conn.Write.wp_proof t cn true a la ra p xs dq _ (writeP (Gg := hG.goose_globalGS) cn true Q W) $$ [HS Hp]
    · iframe Hpoll Hc Hp Hed
      isplitl [HS]
      · iapply writeP_init $$ HS
      icases HQ with (#HQ | #HQ)
      · iapply write_acc cn true Q W xs $$ HQ
      · iapply write_acc_closed cn true Q W xs $$ HQ
    iintro !> %n %err ⟨%w, %res, HS, Hp, %Hw, #HE⟩
    ihave %Hne := net.resErr_netErr _ _ _ _ _ _ _ $$ HE
    obtain ⟨hpre, hn, hnone, -⟩ := Hw
    unfold writeP
    iapply HΦ
    iexists w
    iframe Hp HS
    isplitr
    · ipureintro
      refine ⟨hpre, hn, fun h => ?_⟩
      rcases res with _ | k
      · exact hnone rfl
      · exact absurd h (net.netErr_ne_nil (Hne.2 (by simp)))
    iapply resErr_netErrOrNil _ _ _ _ _ _ _ hed $$ [$Hsys $HE]
  isplitr
  · -- Close
    unfold errMethodOk
    iintro !> !> %Φ - HΦ
    iapply net.Conn.Close.wp_proof t cn true a la ra (fun _ => endClosedLb (Gg := hG.goose_globalGS) cn true) $$ []
    · iframe Hc
      imod close_closed_au cn true $$ His with ⟨%st, %d, HE, HD, Hcl⟩
      imodintro
      iexists st, d
      iframe HE HD
      iintro %res %st' %d' %h HE HD
      imod Hcl $$ %res %st' %d' %h HE HD with ⟨-, H⟩
      imodintro; iexact H
    iintro !> %err ⟨%res, #Hcl, #HE⟩
    iapply HΦ
    iframe Hcl
    iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      iapply deadline_shared_au $$ Hrdl
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetReadDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      iapply deadline_shared_au $$ Hrdl
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetWriteDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      iapply deadline_shared_au $$ Hrdl
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold addrMethodOk
    iexists la
    isplitr
    · iapply netAddr_netAddrOk $$ Hla
    iintro !> !> %Φ - HΦ
    iapply net.Conn.LocalAddr.wp_proof t cn true a la ra $$ Hc HΦ
  isplitr
  · unfold addrMethodOk
    iexists ra
    isplitr
    · iapply netAddr_netAddrOk $$ Hra
    iintro !> !> %Φ - HΦ
    iapply net.Conn.RemoteAddr.wp_proof t cn true a la ra $$ Hc HΦ
  unfold connOptOk
  isplitr
  · iright
    unfold errMethodOk
    iintro !> !> %Φ - HΦ
    iapply net.TCPConn.CloseWrite.wp_proof t cn true a la ra (fun _ => iprop(True)) $$ []
    · iframe Hc
      imod closeWrite_au cn true $$ His with ⟨%st, %d, HE, HD, Hcl⟩
      imodintro
      iexists st, d
      iframe HE HD
      iintro %res %d' %h HE HD
      imod Hcl $$ %res %d' %h HE HD with -
      imodintro; itrivial
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    isplitl
    · iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
    · imodintro; itrivial
  ihave #Hprom : (∀ m : GoString, connPromoted (GF := GF) ⟨go.GoType.PointerType net.TCPConn.ty, #t⟩ cn m) $$ []
  · iintro %m
    unfold connPromoted
    iright
    iexists t, a, la, ra
    iframe Hc
    iintro !> %v %Φ H
    iexact H
  isplitr
  · iapply Hprom
  isplitr
  · iapply Hprom
  isplitr
  · iapply Hprom
  ipureintro
  refine ⟨?_, ?_, ?_⟩
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"ConnectionState"
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"HandshakeContext"
  · unfold net.TCPConn.ty crypto.tls.Conn.ty
    intro h; cases h

/-- **An open listener of the network, shared**: the right to serve it, and the fact any thread closes it with. The
protocols of the addresses it takes are set (at an address `la`, `la`'s alone). -/
theorem netListenerOpenOn_lisServe (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    netListenerOpenOn (hG := hG) l la ∗
        □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)) ⊢
      |={⊤}=> lisServe l (tcpAccepted la P Q) ∗ lisClosable l := by
  unfold netListenerOpenOn
  iintro ⟨⟨%hX, %t, %lv, %x, %hl, #Hla, Hlis, #Hon⟩, #HP⟩
  subst hl
  imod lisInv_alloc _ _ lv la true $$ Hlis with #Hinv
  ihave #Hsys := net.lisAt_errnoOk _ _ _ $$ Hla
  ihave #Hsh : lisSharedOk (GF := GF) ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩ $$ []
  · unfold lisSharedOk
    isplitr
    · unfold errMethodOk
      iintro !> !> %Φ - HΦ
      iapply net.Listener.Close.wp_proof t lv x la (fun _ => iprop(True)) $$ []
      · iframe Hla Hon
        iapply lisClose_au $$ Hinv
      iintro !> %err ⟨%res, -, #HE⟩
      iapply HΦ
      isplitl
      · iapply resErr_netErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
      · imodintro; itrivial
    isplitr
    · unfold addrMethodOk
      iexists x
      isplitr
      · iunfold net.lisAt at Hla
        icases Hla with ⟨%nw, -, -, #Hx, -⟩
        iapply netAddr_netAddrOk $$ Hx
      iintro !> !> %Φ - HΦ
      iapply net.TCPListener.Addr.wp_proof t lv x $$ Hla HΦ
    isplitr
    · iintro !> %Φ HΦ
      wp_auto
      iapply HΦ
    · ipureintro
      method_set (go.GoType.PointerType net.TCPListener.ty) go!"ServeConnFunc"
  imodintro
  isplitl
  · unfold lisServe
    iexists ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩, iprop(True)
    iframe Hsh
    isplitr
    · ipureintro; rfl
    isplitl
    · unfold lisAcceptOk
      iintro !> !> %Φ - HΦ
      iapply wp_fupd
      iapply net.Listener.Accept.wp_proof t lv x la (fun _ => iprop(True))
        (fun a cn => iprop(connEnd (Gg := hG.goose_globalGS) cn true (Q a) (P a) [] [] ∗
          connFresh (Gg := hG.goose_globalGS) cn true ∗ rdlTok (Gg := hG.goose_globalGS) cn true false)) $$ []
      · iframe Hla Hon
        iapply accept_addrs_shared_rdl_au la P Q $$ HP Hinv
      iintro !> %c %err H
      icases H with (⟨%Herr, %cn, %a, %Ha, #Hc, Hend, Hfr, Hrdl⟩ | ⟨%k, -, #HE⟩)
      · imod rdlShared_alloc _ _ _ $$ Hrdl with #Hrdl
        iunfold net.isConn at Hc
        icases Hc with ⟨%tc, %la', %ra, %hc, #Hca⟩
        subst hc
        iunfold connEnd at Hend
        icases Hend with ⟨Hsend, Hrecv⟩
        ihave #His := sendTok_connIs _ _ _ _ $$ Hsend
        imodintro
        iapply HΦ
        isplitr
        · itrivial
        ileft
        isplitr
        · ipureintro; exact Herr
        unfold tcpAccepted
        iexists a, cn, tc, la', ra
        iframe Hca
        isplitr
        · ipureintro; exact Ha
        isplitr
        · ipureintro; rfl
        unfold netConnOk
        iexists ⟨go.GoType.PointerType net.TCPConn.ty, #tc⟩, recvTokL (Gg := hG.goose_globalGS) cn true (P a)
        iframe Hsend Hfr
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply connAt_connOk $$ [$Hca $His $Hrdl]
        · iapply recvTok_L $$ Hrecv
      · imodintro
        iapply HΦ
        isplitr
        · itrivial
        iright
        iapply resErr_netErrOk _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
    · itrivial
  · unfold lisClosable
    iexists ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩
    iframe Hsh
    ipureintro; rfl

/-- `netListenerOpenOn_lisServe` at a valid address, whose protocols are `P`, `Q`. -/
theorem netListenerOpen_lisServe (l : GoInterface) (a : GoString) (P Q : Proto GF) :
    netListenerOpen (hG := hG) l a ∗ addrProto (Gg := hG.goose_globalGS) a P Q ⊢
      |={⊤}=> lisServe l (tcpAccepted a (fun _ => P) (fun _ => Q)) ∗ lisClosable l := by
  iintro ⟨Hl, #HP⟩
  ihave %hok := addrTok_ok (GF := GF) a $$ [HP]
  · iapply addrProto_tok $$ HP
  iapply netListenerOpenOn_lisServe
  isplitl [Hl]
  · iapply netListenerOpen_on $$ Hl
  iintro !> %a' %ha'
  have e : a = a' := (lisAccepts_addrOk hok).mp ha'.2
  subst e
  iexact HP

end laws

end EtcdGrove
end Perennial
