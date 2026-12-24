/-
**The `*net.TCPListener` meets the listener contract** (`Proof/net/ListenerOk.lean`): an open listener
(`netListenerOpenOn`, what `net.Listen` gives) at `la`, whose addresses' protocols are set, gives the right to serve it
(`lisServe`, its connections `tcpAccepted`) and the fact any thread closes it with (`lisClosable`):
`netListenerOpenOn_lisServe`. So does a listener served while others may close it (#102's `netListenerServe`):
`netListenerServe_lisServe`. Below them: an operation's error is `netErrOk` (`resErr_netErrOk`), a `*net.TCPAddr` is
`netAddrOk` (`netAddr_netAddrOk`), a `*net.TCPConn` has the methods of a connection (`connAt_connMethodsOk`).

The read deadline's ghost state is shared (`rdlShared`): a server sets the read deadline from one goroutine while
another reads, so the end's exclusive `rdlTok` is in an invariant (and with it what `rdlTok` alone gives, that a read
does not time out: the servers do not use it).

A linking module (`CLAUDE.md`, "Import tiers"): it composes the net package's results (`Net/Proof/net`).
-/
module

public import Proof.net.ListenerFwd
import all Proof.net.ListenerOk
import all Proof.net.ListenerServe
public import Proof.net.ListenerServe
public import Perennial.Ghost.GhostVar
public import Net.Proof.net.AtAddr
public import Net.Proof.net.ConnIo
public import Net.Proof.net.OpErrorMsg
public import Net.Proof.net.OpError__Timeout
public import Net.Proof.net.OpError__Temporary
public import Net.Proof.net.TCPAddr__Network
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

/-- **The reader's state of an accepted `*net.TCPConn`** (`connReadOk`'s `Rd`): `recvTokL`; once it ended, the end reads
nothing more (`readDead`). -/
def tcpRd (cn : Nat) (P : Proto GF) (e : Bool) (R : List w8) : IProp GF :=
  iprop(recvTokL (Gg := hG.goose_globalGS) cn true P R ∗ (⌜e = true⌝ → readDead (Gg := hG.goose_globalGS) cn true))

theorem tcpRd_new (cn : Nat) (P : Proto GF) (R : List w8) :
    recvTokL (Gg := hG.goose_globalGS) cn true P R ⊢ tcpRd (hG := hG) cn P false R := by
  unfold tcpRd
  iintro H
  iframe H
  iintro %h
  exact absurd h Bool.false_ne_true

/-- `read_dead_au`'s last fact without the read deadline's token: a read that returns EOF leaves the end's reading dead. -/
theorem read_eof_au (cn : Nat) (P : Proto GF) (R : List w8) (n : Nat) :
    recvTokL (Gg := hG.goose_globalGS) cn true P R ⊢
      |={⊤,∅}=> ∃ st d, netEnd (NG (Gg := hG.goose_globalGS)) cn true st ∗ netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d ∗
        ∀ r d', ⌜ReadOutcome st d n r d'⌝ -∗ netEnd (NG (Gg := hG.goose_globalGS)) cn true st -∗
          netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d' ={∅,⊤}=∗
          recvTokL (Gg := hG.goose_globalGS) cn true P (R ++ r.got) ∗
          (⌜r = .eof⌝ → readDead (Gg := hG.goose_globalGS) cn true) := by
  generalize true = s
  unfold recvTokL recvCore connH
  iintro ⟨⟨%γ, %Pd, %Pa, ⟨#He, #Hreg, #Hai, #Hm⟩, %hP, Hr, #Hlb⟩, -⟩
  imod reg_open_full cn γ s (!s) $$ Hreg He
    with ⟨%st, %d, %W, %R0, %x, %c, Hend, Hdir, HwQ, Hr0, Hrd, Hx, Hcc, %Hok, Hcl⟩
  imod addr_open (⊤ \ ↑regN) γ.addr γ.am Pd Pa cn γ (!s) (addrN_regN γ.addr) $$ Hai Hm
    with ⟨%W2, HwQ2, Hpp, Hcl2⟩
  icases w_agree_qq (γ.w (!s)) _ _ $$ HwQ HwQ2 with %h1
  icases r_agree (γ.r (!s)) _ _ $$ Hr Hr0 with %h2
  subst h1 h2
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists st, d
  iframe Hend Hdir
  iintro %r %d' %Hro Hend Hdir
  imod Hmask
  have Hok' := dirOk_read Hok.1 Hro
  imod r_update (γ.r (!s)) _ _ (R ++ r.got) $$ Hr Hr0 with ⟨Hr, Hr0⟩
  ihave #Hlb' := wQ_lb (γ.w (!s)) W $$ HwQ
  ihave #Hlb' := wLb_le (γ.w (!s)) (R ++ r.got) (dirOk_prefix Hok') $$ Hlb'
  ihave #Hpp' : ▷ protoPrefix (sel (!s) Pd Pa) cn (R ++ r.got) $$ [Hpp]
  · iapply later_mono (protoPrefix_le (dirOk_prefix Hok'))
    iexact Hpp
  imod Hcl2 $$ HwQ2 Hpp with -
  imod mono_nat_own_update (GF := GF) (max x (if r = .eof ∨ r = .err .sys then 1 else 0))
    (Nat.le_max_left _ _) $$ Hx with ⟨Hx, #Hxlb⟩
  imod mono_nat_own_update (GF := GF) (max c (if r = .err .closed then 1 else 0))
    (Nat.le_max_left _ _) $$ Hcc with ⟨Hcc, #Hclb⟩
  have hp : DirOk d' W (R ++ r.got) ∧
      (1 ≤ max x (if r = .eof ∨ r = .err .sys then 1 else 0) → d'.dead) ∧
      (1 ≤ max c (if r = .err .closed then 1 else 0) → st.closed = true) := by
    refine ⟨Hok', fun hx => ?_, fun hc => ?_⟩
    · by_cases hr : r = .eof ∨ r = .err .sys
      · exact readOutcome_dead_of Hro hr
      · simp only [hr, ↓reduceIte, Nat.max_zero] at hx
        exact (readOutcome_dead (Hok.2.1 hx) Hro).1
    · by_cases hr : r = .err .closed
      · subst hr; exact readOutcome_closed_of Hro
      · simp only [hr, ↓reduceIte, Nat.max_zero] at hc
        exact Hok.2.2 hc
  imod Hcl $$ Hend Hdir HwQ Hr0 Hrd Hx Hcc %hp with -
  imodintro
  isplitl [Hr]
  · isplitl [Hr]
    · iexists γ, Pd, Pa
      iframe He Hreg Hai Hm Hr Hlb'
      ipureintro; exact hP
    · rw [← hP]; iexact Hpp'
  · iintro %hr0
    have hr : r = .eof ∨ r = .err .sys ∨ r = .err .closed := .inl hr0
    unfold readDead
    iexists γ
    iframe He
    by_cases hc : r = .err .closed
    · iright
      iapply monoNatLbOwn_le 1 ?_ $$ Hclb
      rw [if_pos hc]; exact Nat.le_max_right _ _
    · ileft
      iapply monoNatLbOwn_le 1 ?_ $$ Hxlb
      have hr' : r = .eof ∨ r = .err .sys := by
        rcases hr with h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h hc
      rw [if_pos hr']; exact Nat.le_max_right _ _

/-- `Read`'s update from `tcpRd`. -/
theorem tcpRd_au (cn : Nat) (P : Proto GF) (e : Bool) (R : List w8) (n : Nat) :
    tcpRd (hG := hG) cn P e R ⊢
      |={⊤,∅}=> ∃ st d, netEnd (NG (Gg := hG.goose_globalGS)) cn true st ∗ netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d ∗
        ∀ r d', ⌜ReadOutcome st d n r d'⌝ -∗ netEnd (NG (Gg := hG.goose_globalGS)) cn true st -∗
          netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d' ={∅,⊤}=∗
          tcpRd (hG := hG) cn P (e || decide (r = .eof)) (R ++ r.got) ∗
          ⌜r.got.length ≤ n ∧ (r = .bytes [] → n = 0) ∧ (e = true → r.got = [])⌝ := by
  unfold tcpRd
  iintro ⟨HR, #Hd⟩
  cases e
  · imod read_eof_au cn P R n $$ HR with ⟨%st, %d, HE, HD, Hcl⟩
    imodintro
    iexists st, d
    iframe HE HD
    iintro %r %d' %Hrd HE HD
    imod Hcl $$ %r %d' %Hrd HE HD with ⟨HR, #Hr⟩
    imodintro
    iframe HR
    isplit
    · iintro %h
      iapply Hr
      ipureintro; simpa using h
    · ipureintro
      exact ⟨(readOutcome_got_le Hrd).1, (readOutcome_got_le Hrd).2, fun h => absurd h Bool.false_ne_true⟩
  · ihave #Hdead := Hd $$ []
    · ipureintro; rfl
    imod read_after_dead_au cn true P R n $$ [$HR $Hdead] with ⟨%st, %d, HE, HD, Hcl⟩
    imodintro
    iexists st, d
    iframe HE HD
    iintro %r %d' %Hrd HE HD
    imod Hcl $$ %r %d' %Hrd HE HD with ⟨HR, %hr⟩
    imodintro
    rw [hr.1, List.append_nil]
    iframe HR
    isplit
    · iintro -; iexact Hdead
    · ipureintro
      exact ⟨Nat.zero_le _, (readOutcome_got_le Hrd).2, fun _ => rfl⟩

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

/-- A failure's `*OpError` meets `connErrOk`. -/
theorem resErr_connErrOk (k : NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface) (hed : net.edTyped ed) :
    syscall.errnoOk (GF := GF) ∗ net.resErr (some k) op src addr ed nm err ⊢ connErrOk (GF := GF) err := by
  iintro ⟨#Hsys, #HE⟩
  unfold connErrOk
  isplit
  · iapply resErr_netErrOk k op src addr ed nm err hed $$ [$Hsys $HE]
  iunfold net.resErr at HE
  icases HE with ⟨%e, #Hop, #Hk, -, #Hsrc, #Haddr⟩
  ihave #Hown := net.kindErr_netOwnErr _ _ _ _ hed $$ Hk
  icases net.opErr_opErrOk _ _ _ _ _ $$ [$Hop $Hown $Hsrc $Haddr] with ⟨%pe, %v, %Herr, #Hpe, #Hok⟩
  iexists pe, v
  iframe Hpe Hok
  ipureintro; exact Herr

theorem resErr_connErrOrNil (res : Option NetErr) (op : GoString) (src addr : GoInterface) (ed : Option GoInterface)
    (nm : GoString → Prop) (err : GoInterface) (hed : net.edTyped ed) :
    syscall.errnoOk (GF := GF) ∗ net.resErr res op src addr ed nm err ⊢ connErrOrNil (GF := GF) err := by
  iintro ⟨#Hsys, #HE⟩
  unfold connErrOrNil
  cases res with
  | none => ileft; iunfold net.resErr at HE; iexact HE
  | some k => iright; iapply resErr_connErrOk k op src addr ed nm err hed $$ [$Hsys $HE]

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
    iapply net.TCPAddr.Network.wp_proof p $$ []
    · itrivial
    iintro !> -
    iapply HΦ

/-- `io.EOF`'s value is `connEOF`. -/
theorem eof_connEOF (eof : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ globalAddr io.EOF ↦□ eof ⊢ connEOF (GF := GF) eof := by
  iintro ⟨#Hio, #He⟩
  unfold connEOF
  iframe He
  iapply eof_netErrOk $$ [$Hio $He]

/-- **A `*net.TCPConn` that is the acceptor's end of `cn` has the methods of a connection**, its reader's state
`tcpRd`. -/
theorem connAt_connMethodsOk (t : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface) (P Q : Proto GF) :
    net.connAt (GF := GF) t cn true a la ra ∗ connIs (Gg := hG.goose_globalGS) cn ∗ rdlShared (hG := hG) cn ⊢
      connMethodsOk ⟨go.GoType.PointerType net.TCPConn.ty, #t⟩ cn P Q (tcpRd (hG := hG) cn P) := by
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
  unfold connMethodsOk
  isplitr
  · -- Read
    unfold connReadOk
    iintro !> %e %R %p %xs !> %Φ ⟨%hpos, HP, Hp⟩ HΦ
    ihave %Hlen := ownSlice_len _ _ _ $$ Hp
    have hpl : p.len.toNat = xs.length := by rw [Hlen.1]; word
    iapply net.Conn.Read.wp_proof t cn true a la ra p xs eof _
      (fun r => iprop(tcpRd (hG := hG) cn P (e || decide (r = .eof)) (R ++ r.got) ∗
        ⌜r.got.length ≤ p.len.toNat ∧ (r = .bytes [] → p.len.toNat = 0) ∧ (e = true → r.got = [])⌝)) $$ [HP Hp]
    · iframe Hio Hpoll Hc Hp Heof Hed
      iapply tcpRd_au cn P e R p.len.toNat $$ HP
    iintro !> %k %err ⟨%r, %bs', ⟨HP, %Hrl⟩, Hp, %Hout, HE⟩
    iapply HΦ
    unfold connReadPost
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
        have := Hrl.2.1 rfl; omega
      have he : e = false := by
        cases e
        · rfl
        · exact absurd (Hrl.2.2 rfl) hb1
      subst he
      have hb2 : 1 ≤ bs.length := by
        rcases bs with _ | ⟨b, bs⟩
        · exact absurd rfl hb1
        · simp
      isimp only [reduceCtorEq, _root_.decide_false, Bool.or_false] at HP
      iexists bs, false
      rw [List.take_of_length_le Hrl.1]
      iframe Hp HP
      isplitr
      · ipureintro
        refine ⟨?_, Hrl.1⟩
        rw [Nat.min_eq_right Hrl.1] at hk
        have : sint.nat k = (sint.Z k).toNat := rfl
        omega
      ileft; ipureintro; exact ⟨rfl, hb1, rfl, rfl⟩
    | eof =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      isimp only [ReadRes.got, List.append_nil, _root_.decide_true, Bool.or_true] at HP
      iexists [], true
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe Hp HP
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright; iright
      isplitr
      · ipureintro; trivial
      iapply eof_connEOF $$ [$Hio $Heof]
    | err ke =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with #HE
      isimp only [ReadRes.got, List.append_nil, reduceCtorEq, _root_.decide_false, Bool.or_false] at HP
      iexists [], e
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe Hp HP
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright; ileft
      isplitr
      · ipureintro; trivial
      iapply resErr_connErrOk _ _ _ _ _ _ _ hed $$ [$Hsys $HE]
  isplitr
  · -- what was read
    unfold connReadLaw
    iintro !> %e %R HR
    iunfold tcpRd at HR
    icases HR with ⟨HR, #Hd⟩
    icases recvTokL_sentLb _ _ _ _ $$ HR with ⟨HR, #Hlb⟩
    icases recvTokL_proto _ _ _ _ $$ HR with ⟨HR, HP⟩
    isimp only [Bool.not_true] at Hlb
    isplitl [HR]
    · unfold tcpRd
      iframe HR Hd
    iframe HP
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
    iapply resErr_connErrOrNil _ _ _ _ _ _ _ hed $$ [$Hsys $HE]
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
    iapply resErr_connErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetReadDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      iapply deadline_shared_au $$ Hrdl
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    iapply resErr_connErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetWriteDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      iapply deadline_shared_au $$ Hrdl
    iintro !> %err ⟨%res, -, #HE⟩
    iapply HΦ
    iapply resErr_connErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  isplitr
  · unfold connAddrsOk
    iexists t, a, la, ra
    iframe Hc
    isplitr
    · iapply netAddr_netAddrOk $$ Hla
    isplitr
    · iapply netAddr_netAddrOk $$ Hra
    isplitr
    · iintro !> !> %Φ - HΦ
      iapply net.Conn.LocalAddr.wp_proof t cn true a la ra $$ Hc HΦ
    · iintro !> !> %Φ - HΦ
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
    iintro !> %v %Φ %_ H
    iexact H
  isplitr
  · iapply Hprom
  isplitr
  · iright; iapply Hprom
  isplitr
  · iapply Hprom
  isplitr
  · iapply Hprom
  ipureintro
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"ConnectionState"
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"HandshakeContext"
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"ReadOnReady"
  · method_set (go.GoType.PointerType net.TCPConn.ty) go!"PassServerTransport"
  · unfold net.TCPConn.ty crypto.tls.Conn.ty
    intro h; cases h

/-- **A `*net.TCPListener`'s right to be served, from the updates its methods take**: `Close`'s, by any thread, and
`Accept`'s, by who holds `A`, which `Accept` gives back. Wherever the listener's state is kept (an invariant made here,
`netListenerOpenOn_lisServe`, or the one of #102's `netListenerServe`), these two are all that is needed of it. Private: `A` is the caller's choice, so whoever could use this could take a trivial one
and accept beside the server (`lisServe`'s docstring). -/
private theorem tcpLis_serve (t : Loc) (lv : w64) (x : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (A : IProp GF) :
    net.lisAt (GF := GF) t lv x ∗ netLisOn (extLocalGS netExt (L := hG.goose_localGS)) lv la ∗
      □ (|={⊤,∅}=> ∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la o ∗
          ∀ res, ⌜LisCloseOutcome o res false⌝ -∗
            netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la false ={∅,⊤}=∗ True) ∗
      □ (A -∗
        ((|={⊤,∅}=> ∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la o ∗
            (netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la o ={∅,⊤}=∗ A)) ∧
          ∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ -∗
            |={⊤,∅}=> ∃ o S, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la o ∗
              netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a S ∗
              (⌜o = true⌝ -∗ ∀ cn, ⌜cn ∈ S⌝ -∗ netLis (extLocalGS netExt (L := hG.goose_localGS)) lv la o -∗
                netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a (S \ {[cn]}) -∗
                netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ={∅,⊤}=∗
                  A ∗ connEnd (Gg := hG.goose_globalGS) cn true (Q a) (P a) [] [] ∗
                    connFresh (Gg := hG.goose_globalGS) cn true ∗ rdlTok (Gg := hG.goose_globalGS) cn true false))) ∗
      A ⊢
      lisServe (interface.mkOk (go.GoType.PointerType net.TCPListener.ty) #t) (tcpAccepted la P Q) ∗
        lisClosable (interface.mkOk (go.GoType.PointerType net.TCPListener.ty) #t) := by
  iintro ⟨#Hla, #Hon, #Hcl, #Hacc, HA⟩
  ihave #Hsys := net.lisAt_errnoOk _ _ _ $$ Hla
  ihave #Hsh : lisSharedOk (GF := GF) ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩ $$ []
  · unfold lisSharedOk
    isplitr
    · unfold errMethodOk
      iintro !> !> %Φ - HΦ
      iapply net.Listener.Close.wp_proof t lv x la (fun _ => iprop(True)) $$ []
      · iframe Hla Hon
        iexact Hcl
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
      refine ⟨?_, Or.inr rfl⟩
      method_set (go.GoType.PointerType net.TCPListener.ty) go!"ServeConnFunc"
  isplitl
  · unfold lisServe
    iexists ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩, A
    iframe Hsh HA
    isplitr
    · ipureintro; rfl
    · unfold lisAcceptOk
      iintro !> !> %Φ HA HΦ
      iapply wp_fupd
      iapply net.Listener.Accept.wp_proof t lv x la (fun _ => A)
        (fun a cn => iprop(A ∗ connEnd (Gg := hG.goose_globalGS) cn true (Q a) (P a) [] [] ∗
          connFresh (Gg := hG.goose_globalGS) cn true ∗ rdlTok (Gg := hG.goose_globalGS) cn true false)) $$ [HA]
      · iframe Hla Hon
        iapply Hacc $$ HA
      iintro !> %c %err H
      icases H with (⟨%Herr, %cn, %a, %Ha, #Hc, HA, Hend, Hfr, Hrdl⟩ | ⟨%k, HA, #HE⟩)
      · imod rdlShared_alloc _ _ _ $$ Hrdl with #Hrdl
        iunfold net.isConn at Hc
        icases Hc with ⟨%tc, %la', %ra, %hc, #Hca⟩
        subst hc
        iunfold connEnd at Hend
        icases Hend with ⟨Hsend, Hrecv⟩
        ihave #His := sendTok_connIs _ _ _ _ $$ Hsend
        imodintro
        iapply HΦ
        iframe HA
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
        iexists ⟨go.GoType.PointerType net.TCPConn.ty, #tc⟩, tcpRd (hG := hG) cn (P a)
        iframe Hsend Hfr
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply connAt_connMethodsOk $$ [$Hca $His $Hrdl]
        · iapply tcpRd_new
          iapply recvTok_L $$ Hrecv
      · imodintro
        iapply HΦ
        iframe HA
        iright
        iapply resErr_netErrOk _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
  · unfold lisClosable
    iexists ⟨go.GoType.PointerType net.TCPListener.ty, #t⟩
    iframe Hsh
    ipureintro; rfl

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
  imod ghostVar_alloc (GF := GF) () with ⟨%γ, Hγ⟩
  imodintro
  iapply tcpLis_serve t lv x la P Q (ghostVar γ 1 ())
  iframe Hla Hon Hγ
  isplitr
  · iintro !>
    iapply lisClose_au $$ Hinv
  iintro !> Hγ
  ihave H := accept_addrs_shared_rdl_au la P Q _ _ $$ HP Hinv
  isplit
  · icases H with ⟨H, -⟩
    imod H with ⟨%o, Hl, Hk⟩
    imodintro
    iexists o
    iframe Hl
    iintro Hl
    imod Hk $$ Hl with -
    imodintro
    iexact Hγ
  · icases H with ⟨-, H⟩
    iintro %a %ha
    imod H $$ %a %ha with ⟨%o, %S, Hl, Hp, Hk⟩
    imodintro
    iexists o, S
    iframe Hl Hp
    iintro %ho %cn %hcn Hl Hp #Hat
    imod Hk $$ %ho %cn %hcn Hl Hp Hat with H
    imodintro
    iframe Hγ H

theorem netServeN_addrN (γ : GName) (a : GoString) : (↑(netServeN γ) : CoPset) ⊆ ⊤ \ ↑(addrN a) := by
  intro p hp
  rw [Std.LawfulSet.mem_diff]
  refine ⟨CoPset.mem_full, fun h' => ?_⟩
  have h1 := nclose_subseteq _ γ p hp
  have h2 := nclose_subseteq _ a p h'
  exact ndot_ne_disjoint nroot (show "net_listener_serve" ≠ "netproto_addr" by decide) p ⟨h1, h2⟩

/-- The update `Accept` takes of a listener served while others may close it (#102's `netLisServer`), for a connection
dialed to `a`: `accept_shared_au_at` (`GooseLang/Ext/Net/Proto.lean`), the listener's state opened with the right to
serve. -/
theorem accept_serve_au_at (la a : GoString) (P Q : Proto GF) (hL : NetLocalGS GF) (γ : GName) (lv : w64) :
    ⊢ addrProto (Gg := hG.goose_globalGS) a P Q -∗ netLisServer hL γ lv la -∗ ghostVar γ 1 () -∗
      |={⊤,∅}=> ∃ o S, netLis hL lv la o ∗ netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a S ∗
        (⌜o = true⌝ -∗ ∀ cn, ⌜cn ∈ S⌝ -∗ netLis hL lv la o -∗
          netPend (extGlobalGS netExt (G := hG.goose_globalGS)) a (S \ {[cn]}) -∗
          netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ={∅,⊤}=∗
            ghostVar γ 1 () ∗ connEnd (Gg := hG.goose_globalGS) cn true Q P [] [] ∗
              connFresh (Gg := hG.goose_globalGS) cn true ∗ rdlTok (Gg := hG.goose_globalGS) cn true false) := by
  unfold addrProto
  iintro ⟨%γa, #Hai, -, #Ht, #Hreg⟩ #Hs Hγ
  iunfold netLisServer at Hs
  iinv Hai with Hj Hclose
  iunfold addrInvP at Hj
  icases Hj with ⟨%S, %cmA, >Hp, >HaA, >Hdeps, >Hes, Hps⟩
  imod Hs $$ %_ %(netServeN_addrN γ a) Hγ with ⟨%o, Hl, Hclose'⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists o, S
  iframe Hl Hp
  iintro %ho %cn %HcS Hl Hp #Hat
  imod Hmask
  imod Hclose' $$ Hl with Hγ
  have hl : PartialMap.get? (setMap S) cn = some () := by
    rw [gmap_get?_eq]; exact (GMap.elem_of_gset _ _).1 HcS
  icases (BigSepM.bigSepM_delete hl).1 $$ Hdeps with ⟨Hd, Hdeps⟩
  rw [setMap_delete]
  imod Hclose $$ [Hp HaA Hdeps Hes Hps] with -
  · inext
    unfold addrInvP
    iexists S \ {[cn]}, cmA
    iframe Hp HaA Hdeps Hes Hps
  imod pendRes_take a γa P Q cn $$ Hai Hreg Hd with ⟨Hc, Hf, Hdl⟩
  imodintro
  iframe Hγ Hc Hf Hdl

/-- **A listener served while others may close it (#102) meets the contract**: the right to serve it at `a`, whose
protocols are set, is the right to serve it as any listener. It consumes `netListenerServe`, so nobody else accepts. -/
theorem netListenerServe_lisServe (l : GoInterface) (a : GoString) (P Q : Proto GF) :
    netListenerServe (hG := hG) l a ∗ addrProto (Gg := hG.goose_globalGS) a P Q ⊢
      lisServe l (tcpAccepted a (fun _ => P) (fun _ => Q)) ∗ lisClosable l := by
  unfold netListenerServe
  iintro ⟨⟨%hX, %t, %lv, %x, %γ, %hl, #Hla, #Hat, #Hc, #Hs, Hγ⟩, #HP⟩
  subst hl
  ihave %hok := addrTok_ok (GF := GF) a $$ [HP]
  · iapply addrProto_tok $$ HP
  iapply tcpLis_serve t lv x a (fun _ => P) (fun _ => Q) (ghostVar γ 1 ())
  iframe Hla Hγ
  isplitr
  · iapply netLisAt_on $$ Hat
  isplitr
  · iintro !>
    iunfold netLisCloser at Hc
    ihave Ho : (|={⊤, ⊤ \ ↑(netServeN γ)}=> ∃ o, netLis (extLocalGS netExt (L := hG.goose_localGS)) lv a o ∗
        (netLis (extLocalGS netExt (L := hG.goose_localGS)) lv a false ={⊤ \ ↑(netServeN γ), ⊤}=∗ True)) $$ []
    · iapply Hc $$ %⊤ %CoPset.subseteq_top
    imod Ho with ⟨%o, Hk, Hclose⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists o
    iframe Hk
    iintro %res %- Hk
    imod Hmask
    iapply Hclose $$ Hk
  iintro !> Hγ
  isplit
  · iunfold netLisServer at Hs
    imod Hs $$ %⊤ %CoPset.subseteq_top Hγ with ⟨%o, Hk, Hclose⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists o
    iframe Hk
    iintro Hk
    imod Hmask
    iapply Hclose $$ Hk
  · iintro %b %hb
    have e : a = b := (lisAccepts_addrOk hok).mp hb.2
    subst e
    iapply accept_serve_au_at $$ HP Hs Hγ

/-- `netListenerServe_lisServe`, the connections of any type (what a server's spec asks of a listener). -/
theorem netListenerServe_lisServe_net (l : GoInterface) (a : GoString) (P Q : Proto GF) :
    netListenerServe (hG := hG) l a ∗ addrProto (Gg := hG.goose_globalGS) a P Q ⊢
      lisServe l (netAccepted a (fun _ => P) (fun _ => Q)) ∗ lisClosable l := by
  iintro H
  icases netListenerServe_lisServe l a P Q $$ H with ⟨Hl, #Hc⟩
  iframe Hc
  iapply lisServe_mono $$ [$Hl]
  iintro !> %c Hc'
  imodintro
  iapply tcpAccepted_netAccepted $$ Hc'

/-- `netListenerOpenOn_lisServe`, the connections of any type. -/
theorem netListenerOpenOn_lisServe_net (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    netListenerOpenOn (hG := hG) l la ∗
        □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)) ⊢
      |={⊤}=> lisServe l (netAccepted la P Q) ∗ lisClosable l := by
  iintro H
  imod netListenerOpenOn_lisServe l la P Q $$ H with ⟨Hl, #Hc⟩
  imodintro
  iframe Hc
  iapply lisServe_mono $$ [$Hl]
  iintro !> %c Hc'
  imodintro
  iapply tcpAccepted_netAccepted $$ Hc'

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
