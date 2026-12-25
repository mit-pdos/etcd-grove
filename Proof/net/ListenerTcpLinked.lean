/-
**The `*net.TCPListener` meets the listener contract** (`Proof/net/ListenerOk.lean`): an open listener
(`netListenerOpenOn`, what `net.Listen` gives) at `la`, whose addresses' protocols are set, gives the right to serve it
(`lisServe`, its connections `tcpAccepted`) and the fact any thread closes it with (`lisClosable`):
`netListenerOpenOn_lisServe`. So does a listener served while others may close it (#102's `netListenerServe`):
`netListenerServe_lisServe`. Below them: an operation's error is `netErrOk` (`resErr_netErrOk`), a `*net.TCPAddr` is
`netAddrOk` (`netAddr_netAddrOk`), a `*net.TCPConn` has the methods of a connection (`connAt_connMethodsOk`).

The read deadline's ghost state is shared (`rdlShared`): a server sets the read deadline from one goroutine while
another reads, so the end's exclusive `rdlTok` is in an invariant, with the count of the calls that set it. The right to make them
(`rdlD`) stays with the server. A `Read` that timed out keeps the count then (`netExpired`, D27 of the net extension), and no read
returns a byte before the next call.

A linking module (`CLAUDE.md`, "Import tiers"): it composes the net package's results (`Net/Proof/net`).
-/
module

public import Proof.net.ListenerFwd
public import Proof.net.ListenerDeadline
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

/-- The count of the server's calls that set the read deadline (`rdlLaws`' `D`): the right to make them, made `k` times. -/
def rdlD (γn : GName) (k : Nat) : IProp GF := monoNatAuthOwn γn (1 : Qp).half k

/-- They were made at least `k` times (`rdlLaws`' `S`). -/
def rdlS (γn : GName) (k : Nat) : IProp GF := monoNatLbOwn γn k

instance rdlS_persistent (γn : GName) (k : Nat) : Persistent (rdlS (hG := hG) γn k) := by
  unfold rdlS; infer_instance

/-- The invariant of the read deadline of the acceptor's end of `cn`: the end's `rdlTok`, and the count `k` of the calls that set
it, which is the end's own count (`NetEnd.rseq`, `m0` before the first) until the end is closed: a call at a closed end fails. -/
def rdlInv (γ : ConnPNames) (γn : GName) (m0 cn : Nat) : IProp GF :=
  iprop(∃ (b : Bool) (m k : Nat), ghostVar (γ.d true) (1 : Qp).half (b, m) ∗ monoNatAuthOwn γn (1 : Qp).half k ∗
    (⌜m = m0 + k⌝ ∨ endClosedLb (Gg := hG.goose_globalGS) cn true))

instance rdlInv_timeless (γ : ConnPNames) (γn : GName) (m0 cn : Nat) : Timeless (rdlInv (hG := hG) γ γn m0 cn) := by
  unfold rdlInv; infer_instance

/-- The read deadline of the acceptor's end of `cn`, set by who has `rdlD`, while another thread reads. -/
def rdlShared (γn : GName) (m0 cn : Nat) : IProp GF :=
  iprop(∃ γ, connElem (Gg := hG.goose_globalGS) cn γ ∗ regCtx (Gg := hG.goose_globalGS) ∗ rdlS (hG := hG) γn 0 ∗
    inv (rdlN cn) (rdlInv (hG := hG) γ γn m0 cn))

instance rdlShared_persistent (γn : GName) (m0 cn : Nat) : Persistent (rdlShared (hG := hG) γn m0 cn) := by
  unfold rdlShared; infer_instance

theorem rdlShared_alloc (E : CoPset) (cn : Nat) (b : Bool) :
    rdlTok (Gg := hG.goose_globalGS) cn true b ⊢
      |={E}=> ∃ γn m0, rdlShared (hG := hG) γn m0 cn ∗ rdlD (hG := hG) γn 0 := by
  unfold rdlTok rdlShared
  iintro ⟨%γ, %m0, #He, #Hreg, Hb⟩
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γn, Hn, #Hlb⟩
  rw [show (1 : Qp) = (1 : Qp).half + (1 : Qp).half from (Qp.half_add_half 1).symm]
  icases ((monoNatAuthOwn_fractional (GF := GF) γn 0).fractional _ _).1 $$ Hn with ⟨Hn, Hn'⟩
  rw [Qp.half_add_half]
  imod inv_alloc (rdlN cn) E (rdlInv (hG := hG) γ γn m0 cn) $$ [Hb Hn'] with #Hinv
  · inext; unfold rdlInv; iexists b, m0, 0; iframe Hb Hn'; ileft; ipureintro; rfl
  imodintro
  iexists γn, m0
  unfold rdlD rdlS
  iframe Hn
  iexists γ
  iframe He Hreg Hlb Hinv

/-- `rdlLaws` of the count. -/
theorem rdlD_laws (γn : GName) (m0 cn : Nat) :
    rdlShared (hG := hG) γn m0 cn ⊢ rdlLaws (rdlD (hG := hG) γn) (rdlS (hG := hG) γn) := by
  unfold rdlShared rdlLaws
  iintro ⟨%γ, -, -, #H0, -⟩
  isplitr
  · iintro !> %k H
    unfold rdlD rdlS
    ihave #Hlb := monoNatLbOwn_get _ _ _ $$ H
    iframe H Hlb
  isplitr
  · iintro !> %k %j H Hlb
    unfold rdlD rdlS
    icases monoNatLbOwn_valid _ _ _ _ $$ H Hlb with %h
    ipureintro; exact h.2
  isplitr
  · iintro !> %k #H
    imodintro; iexact H
  · imodintro; iexact H0

/-- The update of `SetReadDeadline` and `SetDeadline`, by who has the right to call them: it counts the call. One that fails found
the end closed, which reads nothing more. -/
theorem deadline_counted_au (γn : GName) (m0 cn j : Nat) (kind : w64) (hk : kind ≠ W64 2) (set : Bool) :
    rdlShared (hG := hG) γn m0 cn ∗ rdlD (hG := hG) γn j ⊢
      |={⊤,∅}=> ∃ st, netEnd (NG (Gg := hG.goose_globalGS)) cn true st ∗
        ∀ res st', ⌜DeadlineOutcome st kind set res st'⌝ -∗ netEnd (NG (Gg := hG.goose_globalGS)) cn true st' ={∅,⊤}=∗
          rdlD (hG := hG) γn (j + 1) ∗ (⌜res = none⌝ ∨ readDead (Gg := hG.goose_globalGS) cn true) := by
  unfold rdlShared rdlD
  iintro ⟨⟨%γ, #He, #Hreg, -, #Hinv⟩, HD⟩
  imod reg_open_full cn γ true true $$ Hreg He
    with ⟨%st, %d, %W, %R, %x, %c, Hend, Hdir, HwQ, Hr, Hrd, Hx, Hcc, %Hok, Hcl⟩
  imod inv_acc (rdlN_regN cn) $$ Hinv with ⟨Hb, Hcli⟩
  iunfold rdlInv at Hb
  icases Hb with ⟨%b, %m, %k, >Hb, >Hn, >Hm⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists st
  iframe Hend
  iintro %res %st' %Hc Hend
  imod Hmask
  icases ghostVar_agree (γ.d true) _ _ _ _ $$ Hb Hrd with %hb
  imod ghostVar_update_halves st'.rdlSt (γ.d true) _ _ $$ Hb Hrd with ⟨Hb, Hrd⟩
  icases monoNatAuthOwn_agree γn _ _ _ _ $$ HD Hn with %hj
  obtain ⟨-, rfl⟩ := hj
  ihave Hn := ((monoNatAuthOwn_fractional (GF := GF) γn j).fractional _ _).2 $$ [$HD $Hn]
  rw [Qp.half_add_half]
  imod mono_nat_own_update (GF := GF) (j + 1) (Nat.le_succ j) $$ Hn with ⟨Hn, -⟩
  rw [show (1 : Qp) = (1 : Qp).half + (1 : Qp).half from (Qp.half_add_half 1).symm]
  icases ((monoNatAuthOwn_fractional (GF := GF) γn (j + 1)).fractional _ _).1 $$ Hn with ⟨Hn, HD⟩
  rw [Qp.half_add_half]
  imod mono_nat_own_update (GF := GF) (max c (if st.closed = true then 1 else 0))
    (Nat.le_max_left _ _) $$ Hcc with ⟨Hcc, #Hclb⟩
  imod Hcli $$ [Hb Hn Hm] with -
  · inext
    unfold rdlInv
    iexists st'.rdl, st'.rseq, j + 1
    isplitl [Hb]
    · rw [show (st'.rdl, st'.rseq) = st'.rdlSt from rfl]
      iexact Hb
    iframe Hn
    by_cases hcl : st.closed = true
    · iright
      unfold endClosedLb
      iexists γ
      iframe He
      iapply monoNatLbOwn_le 1 ?_ $$ Hclb
      rw [ite_eq_left hcl]; exact Nat.le_max_right _ _
    · icases Hm with (%hm | #Hm)
      · ileft; ipureintro
        have h1 := deadlineOutcome_rseq hk (by simpa using hcl) Hc
        have h2 : m = st.rseq := congrArg Prod.snd hb
        omega
      · iright; iexact Hm
  have hp : DirOk d W R ∧ (1 ≤ x → d.dead) ∧
      (1 ≤ max c (if st.closed = true then 1 else 0) → st'.closed = true) := by
    refine ⟨Hok.1, Hok.2.1, fun h => (deadlineOutcome_closed Hc).trans ?_⟩
    by_cases hcl : st.closed = true
    · exact hcl
    · exact Hok.2.2 (by simpa [hcl] using h)
  imod Hcl $$ Hend Hdir HwQ Hr Hrd Hx Hcc %hp with -
  imodintro
  iframe HD
  by_cases hcl : st.closed = true
  · iright
    unfold readDead
    iexists γ
    iframe He
    iright
    iapply monoNatLbOwn_le 1 ?_ $$ Hclb
    rw [ite_eq_left hcl]; exact Nat.le_max_right _ _
  · ileft; ipureintro
    unfold DeadlineOutcome at Hc
    rw [ite_eq_right hcl] at Hc
    exact Hc.1

/-- What the last `Read` of an accepted `*net.TCPConn` leaves (persistent): after a failure, the end reads nothing more
(`readDead`), or its read deadline expired when it had been set `j` times (`netExpired`); once it ended, the end reads nothing more. -/
def tcpLast (m0 cn : Nat) (st : RdSt) : IProp GF :=
  match st with
  | .live => iprop(True)
  | .failed j => iprop(readDead (Gg := hG.goose_globalGS) cn true ∨
      netExpired (NG (Gg := hG.goose_globalGS)) cn true (m0 + j))
  | .ended => readDead (Gg := hG.goose_globalGS) cn true

instance tcpLast_persistent (m0 cn : Nat) (st : RdSt) : Persistent (tcpLast (hG := hG) m0 cn st) := by
  unfold tcpLast; cases st <;> infer_instance

/-- **The reader's state of an accepted `*net.TCPConn`** (`connReadOk`'s `Rd`): `recvTokL`, and what the last `Read` left. -/
def tcpRd (m0 cn : Nat) (P : Proto GF) (st : RdSt) (R : List w8) : IProp GF :=
  iprop(recvTokL (Gg := hG.goose_globalGS) cn true P R ∗ tcpLast (hG := hG) m0 cn st)

theorem tcpRd_new (m0 cn : Nat) (P : Proto GF) (R : List w8) :
    recvTokL (Gg := hG.goose_globalGS) cn true P R ⊢ tcpRd (hG := hG) m0 cn P .live R := by
  unfold tcpRd tcpLast
  iintro H
  iframe H

/-- The reader's state after a non-empty read that returned `r`, the read deadline set `k` times then. -/
def rdNext (st : RdSt) (r : ReadRes) (k : Nat) : RdSt :=
  match r with
  | .bytes _ => .live
  | .eof => .ended
  | .err _ => if st = .ended then .ended else .failed k

/-- `Read`'s update from the reader's tokens, which reads nothing more (`readDead`), or has not failed, or failed when the read
deadline had been set `j` times (`x`: what the read's spec is told of it). -/
theorem tcpRd_au (γn : GName) (m0 cn k0 : Nat) (P : Proto GF) (st : RdSt) (R : List w8) (n : Nat) (hn : n ≠ 0) (x : Option Nat) :
    rdlShared (hG := hG) γn m0 cn ∗ rdlS (hG := hG) γn k0 ∗ recvTokL (Gg := hG.goose_globalGS) cn true P R ∗
      (readDead (Gg := hG.goose_globalGS) cn true ∨ ⌜st = .live ∨ ∃ j, st = .failed j ∧ x = some (m0 + j)⌝) ⊢
      |={⊤,∅}=> ∃ st0 d, netEnd (NG (Gg := hG.goose_globalGS)) cn true st0 ∗
        netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d ∗
        ∀ r d', ⌜ReadOutcome st0 d n r d' ∧ (∀ k, x = some k → r.got ≠ [] → k < st0.rseq)⌝ -∗
          netEnd (NG (Gg := hG.goose_globalGS)) cn true st0 -∗ netDir (NG (Gg := hG.goose_globalGS)) cn (!true) d' -∗
          (⌜r = .err .timeout⌝ → netExpired (NG (Gg := hG.goose_globalGS)) cn true st0.rseq) ={∅,⊤}=∗
          ∃ k, ⌜k0 ≤ k⌝ ∗ tcpRd (hG := hG) m0 cn P (rdNext st r k) (R ++ r.got) ∗
            ⌜r.got.length ≤ n ∧ r ≠ .bytes [] ∧ (st = .ended → r.got = [])⌝ ∗
            (∀ j, ⌜st = .failed j ∧ r.got ≠ []⌝ → rdlS (hG := hG) γn (j + 1)) := by
  unfold rdlShared recvTokL recvCore connH
  iintro ⟨⟨%γ', #He', -, -, #Hinv⟩, #Hk0,
    ⟨⟨%γ, %Pd, %Pa, ⟨#He, #Hreg, #Hai, #Hm⟩, %hP, Hr, #Hlb⟩, -⟩, #Hst⟩
  icases connElem_agree cn γ γ' $$ He He' with %hγ
  subst hγ
  imod reg_open_full cn γ true (!true) $$ Hreg He
    with ⟨%st0, %d, %W, %R0, %x0, %c, Hend, Hdir, HwQ, Hr0, Hrd, Hx, Hcc, %Hok, Hcl⟩
  -- the count of the calls, against the end's
  imod inv_acc (rdlN_regN cn) $$ Hinv with ⟨Hb, Hcli⟩
  iunfold rdlInv at Hb
  icases Hb with ⟨%b, %m, %k, >Hb, >Hn, >#Htie⟩
  icases ghostVar_agree (γ.d true) _ _ _ _ $$ Hb Hrd with %hb
  have hm : m = st0.rseq := congrArg Prod.snd hb
  ihave %hk0 : ⌜k0 ≤ k⌝ $$ [Hn]
  · unfold rdlS
    icases monoNatLbOwn_valid _ _ _ _ $$ Hn Hk0 with %h
    ipureintro; exact h.2
  ihave #Hk := monoNatLbOwn_get _ _ _ $$ Hn
  ihave %htie : ⌜st0.closed = false → st0.rseq = m0 + k⌝ $$ [Hcc]
  · icases Htie with (%h | #Hc)
    · ipureintro; intro _; omega
    · iunfold endClosedLb at Hc
      icases Hc with ⟨%γ2, #He2, #Hc⟩
      icases connElem_agree cn γ γ2 $$ He He2 with %hγ
      subst hγ
      icases monoNatLbOwn_valid _ _ _ _ $$ Hcc Hc with %h
      ipureintro; intro hcl
      rw [Hok.2.2 h.2] at hcl; cases hcl
  imod Hcli $$ [Hb Hn] with -
  · inext; unfold rdlInv; iexists b, m, k; iframe Hb Hn Htie
  -- whether it reads nothing more
  ihave %hdead : ⌜(d.dead ∨ st0.closed = true) ∨ st = .live ∨ ∃ j, st = .failed j ∧ x = some (m0 + j)⌝ $$ [Hx Hcc]
  · icases Hst with (#Hd | %h)
    · iunfold readDead at Hd
      icases Hd with ⟨%γ2, #He2, #Hd⟩
      icases connElem_agree cn γ γ2 $$ He He2 with %hγ
      subst hγ
      icases lb_or_valid (γ.x (!true)) (γ.c true) x0 c $$ Hx Hcc Hd with %hv
      ipureintro; exact .inl (hv.imp Hok.2.1 Hok.2.2)
    · ipureintro; exact .inr h
  imod addr_open (⊤ \ ↑regN) γ.addr γ.am Pd Pa cn γ (!true) (addrN_regN γ.addr) $$ Hai Hm
    with ⟨%W2, HwQ2, Hpp, Hcl2⟩
  icases w_agree_qq (γ.w (!true)) _ _ $$ HwQ HwQ2 with %h1
  icases r_agree (γ.r (!true)) _ _ $$ Hr Hr0 with %h2
  subst h1 h2
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists st0, d
  iframe Hend Hdir
  iintro %r %d' %Hrx Hend Hdir #Hexp
  obtain ⟨Hro, Hxs⟩ := Hrx
  imod Hmask
  have Hok' := dirOk_read Hok.1 Hro
  imod r_update (γ.r (!true)) _ _ (R ++ r.got) $$ Hr Hr0 with ⟨Hr, Hr0⟩
  ihave #Hlb' := wQ_lb (γ.w (!true)) W $$ HwQ
  ihave #Hlb' := wLb_le (γ.w (!true)) (R ++ r.got) (dirOk_prefix Hok') $$ Hlb'
  ihave #Hpp' : ▷ protoPrefix (sel (!true) Pd Pa) cn (R ++ r.got) $$ [Hpp]
  · iapply later_mono (protoPrefix_le (dirOk_prefix Hok'))
    iexact Hpp
  imod Hcl2 $$ HwQ2 Hpp with -
  imod mono_nat_own_update (GF := GF) (max x0 (if r = .eof ∨ r = .err .sys then 1 else 0))
    (Nat.le_max_left _ _) $$ Hx with ⟨Hx, #Hxlb⟩
  imod mono_nat_own_update (GF := GF) (max c (if r = .err .closed then 1 else 0))
    (Nat.le_max_left _ _) $$ Hcc with ⟨Hcc, #Hclb⟩
  have hp : DirOk d' W (R ++ r.got) ∧
      (1 ≤ max x0 (if r = .eof ∨ r = .err .sys then 1 else 0) → d'.dead) ∧
      (1 ≤ max c (if r = .err .closed then 1 else 0) → st0.closed = true) := by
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
  -- after EOF, `sys` and `closed` it reads nothing more
  ihave #Hdead : (⌜r = .eof ∨ r = .err .sys ∨ r = .err .closed⌝ → readDead (Gg := hG.goose_globalGS) cn true) $$ []
  · iintro %hr
    unfold readDead
    iexists γ
    iframe He
    by_cases hc : r = .err .closed
    · iright
      iapply monoNatLbOwn_le 1 ?_ $$ Hclb
      rw [ite_eq_left hc]; exact Nat.le_max_right _ _
    · ileft
      iapply monoNatLbOwn_le 1 ?_ $$ Hxlb
      have hr' : r = .eof ∨ r = .err .sys := by
        rcases hr with h | h | h
        · exact .inl h
        · exact .inr h
        · exact absurd h hc
      rw [ite_eq_left hr']; exact Nat.le_max_right _ _
  have hopen : r ≠ .err .closed → st0.closed = false := fun h => by
    cases hc : st0.closed with
    | false => rfl
    | true => exact absurd (readOutcome_closed hc Hro).1 h
  have hgot0 : d.dead ∨ st0.closed = true → r.got = [] := fun h => by
    rcases h with h | h
    · exact (readOutcome_dead h Hro).2.1
    · rw [(readOutcome_closed h Hro).1]; rfl
  imodintro
  iexists k
  isplitr
  · ipureintro; exact hk0
  isplitl [Hr]
  · unfold tcpRd tcpLast recvTokL recvCore connH
    isplitl [Hr]
    · isplitl [Hr]
      · iexists γ, Pd, Pa
        iframe He Hreg Hai Hm Hr Hlb'
        ipureintro; exact hP
      · rw [← hP]; iexact Hpp'
    · cases r with
      | bytes bs => simp only [rdNext]; itrivial
      | eof =>
        simp only [rdNext]
        iapply Hdead
        ipureintro; simp
      | err e =>
        by_cases hste : st = .ended
        · simp only [rdNext, hste, ↓reduceIte]
          icases Hst with (#Hd | %h)
          · iexact Hd
          · exfalso
            rcases h with h | ⟨j, h, -⟩ <;> cases h
        · simp only [rdNext, hste, ↓reduceIte]
          cases e with
          | closed => ileft; iapply Hdead; ipureintro; exact .inr (.inr rfl)
          | sys => ileft; iapply Hdead; ipureintro; exact .inr (.inl rfl)
          | timeout =>
            iright
            rw [← htie (hopen (by simp))]
            iapply Hexp
            ipureintro; rfl
  isplitr
  · ipureintro
    refine ⟨(readOutcome_got_le Hro).1, fun h => hn ((readOutcome_got_le Hro).2 h), fun h => ?_⟩
    rcases hdead with hd | hd | ⟨j, hd, -⟩
    · exact hgot0 hd
    · rw [h] at hd; cases hd
    · rw [h] at hd; cases hd
  · iintro %j %hj
    obtain ⟨hj, hg⟩ := hj
    have hlt : j + 1 ≤ k := by
      rcases hdead with hd | hd | ⟨j', hd, hx⟩
      · exact absurd (hgot0 hd) hg
      · rw [hj] at hd; cases hd
      · rw [hj] at hd; cases hd
        have h1 := Hxs _ hx hg
        have h2 := htie (hopen (fun h => hg (by rw [h]; rfl)))
        omega
    unfold rdlS
    iapply monoNatLbOwn_le (j + 1) hlt $$ Hk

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

/-- **A `*net.TCPConn` that is the acceptor's end of `cn` is `connDeadlineFinal`**: `SetReadDeadline` and `SetDeadline` fail only
once it is closed (`DeadlineOutcome`), and a closed end reads nothing. -/
theorem connAt_connDeadlineFinal (γn : GName) (m0 : Nat) (t : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface) (P : Proto GF) :
    net.connAt (GF := GF) t cn true a la ra ∗ rdlShared (hG := hG) γn m0 cn ⊢
      connDeadlineFinal ⟨go.GoType.PointerType net.TCPConn.ty, #t⟩ (rdlD (hG := hG) γn) (tcpRd (hG := hG) m0 cn P) := by
  iintro ⟨#Hc, #Hrdl⟩
  ihave #Hsys := net.connAt_errnoOk _ _ _ _ _ _ $$ Hc
  unfold connDeadlineFinal
  isplit
  · unfold rdlFinalOk
    iintro !> %k %tm !> %Φ HD HΦ
    iapply net.Conn.SetDeadline.wp_proof t cn true a la ra tm (fun res => iprop(rdlD (hG := hG) γn (k + 1) ∗
      (⌜res = none⌝ ∨ readDead (Gg := hG.goose_globalGS) cn true))) $$ [HD]
    · iframe Hc
      iapply deadline_counted_au γn m0 cn k (W64 0) (by decide) $$ [$Hrdl $HD]
    iintro !> %err ⟨%res, ⟨HD, #Hd⟩, #HE⟩
    iapply HΦ
    iframe HD
    isplitr
    · iapply resErr_connErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
    icases Hd with (%h | #Hd)
    · subst h
      ileft; iunfold net.resErr at HE; iexact HE
    · iright
      iintro !> %st %R H
      iunfold tcpRd at H
      icases H with ⟨H, -⟩
      unfold tcpRd tcpLast
      iframe H Hd
  · unfold rdlFinalOk
    iintro !> %k %tm !> %Φ HD HΦ
    iapply net.Conn.SetReadDeadline.wp_proof t cn true a la ra tm (fun res => iprop(rdlD (hG := hG) γn (k + 1) ∗
      (⌜res = none⌝ ∨ readDead (Gg := hG.goose_globalGS) cn true))) $$ [HD]
    · iframe Hc
      iapply deadline_counted_au γn m0 cn k (W64 1) (by decide) $$ [$Hrdl $HD]
    iintro !> %err ⟨%res, ⟨HD, #Hd⟩, #HE⟩
    iapply HΦ
    iframe HD
    isplitr
    · iapply resErr_connErrOrNil _ _ _ _ _ _ _ net.edTyped_none $$ [$Hsys $HE]
    icases Hd with (%h | #Hd)
    · subst h
      ileft; iunfold net.resErr at HE; iexact HE
    · iright
      iintro !> %st %R H
      iunfold tcpRd at H
      icases H with ⟨H, -⟩
      unfold tcpRd tcpLast
      iframe H Hd

/-- **A `*net.TCPConn` that is the acceptor's end of `cn` has the methods of a connection**, its reader's state
`tcpRd`. -/
theorem connAt_connMethodsOk (γn : GName) (m0 : Nat) (t : Loc) (cn : Nat) (a : GoString) (la ra : GoInterface) (P Q : Proto GF) :
    net.connAt (GF := GF) t cn true a la ra ∗ connIs (Gg := hG.goose_globalGS) cn ∗ rdlShared (hG := hG) γn m0 cn ⊢
      connMethodsOk ⟨go.GoType.PointerType net.TCPConn.ty, #t⟩ cn P Q (rdlD (hG := hG) γn) (rdlS (hG := hG) γn)
        (tcpRd (hG := hG) m0 cn P) := by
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
  · iapply rdlD_laws $$ Hrdl
  isplitr
  · -- Read
    unfold connReadOk
    iintro !> %k0 %st %R %p %xs !> %Φ ⟨%hpos, #Hk0, HP, Hp⟩ HΦ
    ihave %Hlen := ownSlice_len _ _ _ $$ Hp
    have hpl : p.len.toNat = xs.length := by rw [Hlen.1]; word
    have hn0 : p.len.toNat ≠ 0 := by omega
    iunfold tcpRd at HP
    icases HP with ⟨HP, #Hst⟩
    -- what the read's spec is told of the last failure
    ihave ⟨%x, #Hx, #Hst'⟩ : (∃ x : Option Nat,
        (∀ k, ⌜x = some k⌝ → netExpired (NG (Gg := hG.goose_globalGS)) cn true k) ∗
        (readDead (Gg := hG.goose_globalGS) cn true ∨ ⌜st = .live ∨ ∃ j, st = .failed j ∧ x = some (m0 + j)⌝)) $$ []
    · iunfold tcpLast at Hst
      cases st with
      | live =>
        iexists none
        isplitr
        · iintro %k %h; cases h
        · iright; ipureintro; exact .inl rfl
      | failed j =>
        simp only
        icases Hst with (#Hd | #He)
        · iexists none
          isplitr
          · iintro %k %h; cases h
          · ileft; iexact Hd
        · iexists some (m0 + j)
          isplitr
          · iintro %k %h; cases h; iexact He
          · iright; ipureintro; exact .inr ⟨j, rfl, rfl⟩
      | ended =>
        iexists none
        isplitr
        · iintro %k %h; cases h
        · ileft; iexact Hst
    iapply net.Conn.Read.wp_proofLcExp t cn true a la ra p xs eof _ x
      (fun r => iprop(∃ k, ⌜k0 ≤ k⌝ ∗ tcpRd (hG := hG) m0 cn P (rdNext st r k) (R ++ r.got) ∗
        ⌜r.got.length ≤ p.len.toNat ∧ r ≠ .bytes [] ∧ (st = .ended → r.got = [])⌝ ∗
        (∀ j, ⌜st = .failed j ∧ r.got ≠ []⌝ → rdlS (hG := hG) γn (j + 1)))) $$ [HP Hp]
    · iframe Hio Hpoll Hc Hp Heof Hed
      isplitr
      · iintro %k %h; iapply Hx $$ %k %h
      · iapply tcpRd_au γn m0 cn k0 P st R p.len.toNat hn0 x $$ [$Hrdl $Hk0 $HP $Hst']
    iintro !> %n %err ⟨%r, %bs', ⟨%k, %hk, HP, %Hrl, HS⟩, Hp, %Hout, HE, -, -⟩
    iapply HΦ
    unfold connReadPost
    rw [hpl] at Hrl
    cases r with
    | bytes bs =>
      obtain ⟨hk', rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      simp only [ReadRes.got] at Hrl
      isimp only [ReadRes.got, rdNext] at HP
      have hb1 : bs ≠ [] := fun h => Hrl.2.1 (by rw [h])
      iexists bs, .live
      rw [List.take_of_length_le Hrl.1]
      iframe Hp HP
      isplitr
      · ipureintro
        refine ⟨?_, Hrl.1⟩
        have := Hrl.1
        omega
      ileft
      isplitr
      · ipureintro; exact ⟨rfl, hb1, fun h => hb1 (Hrl.2.2 h), rfl⟩
      · iintro %j %h
        iapply HS
        ipureintro; exact ⟨h, hb1⟩
    | eof =>
      obtain ⟨rfl, rfl⟩ := Hout
      simp only [net.ReadErr]
      icases HE with %Herr
      subst Herr
      isimp only [ReadRes.got, List.append_nil, rdNext] at HP
      iexists [], .ended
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
      isimp only [ReadRes.got, List.append_nil, rdNext] at HP
      iexists [], (if st = .ended then .ended else .failed k)
      simp only [List.append_nil, List.nil_append, List.length_nil, List.drop_zero]
      iframe Hp HP
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _⟩
      iright; ileft
      isplitr
      · ipureintro
        exact ⟨trivial, fun h => ite_eq_left h, fun h => ⟨k, hk, ite_eq_right h⟩⟩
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
  · iapply rdlFinalOk_methodOk _ _ (tcpRd (hG := hG) m0 cn P)
    ihave #H := connAt_connDeadlineFinal γn m0 t cn a la ra P $$ [$Hc $Hrdl]
    iunfold connDeadlineFinal at H
    icases H with ⟨#H, -⟩
    iexact H
  isplitr
  · iapply rdlFinalOk_methodOk _ _ (tcpRd (hG := hG) m0 cn P)
    ihave #H := connAt_connDeadlineFinal γn m0 t cn a la ra P $$ [$Hc $Hrdl]
    iunfold connDeadlineFinal at H
    icases H with ⟨-, #H⟩
    iexact H
  isplitr
  · unfold deadlineMethodOk
    iintro !> %tm !> %Φ - HΦ
    iapply net.Conn.SetWriteDeadline.wp_proof t cn true a la ra tm (fun _ => iprop(True)) $$ []
    · iframe Hc
      imod deadline_w_au cn true $$ His with ⟨%st, HE, Hcl⟩
      imodintro
      iexists st
      iframe HE
      iintro %res %st' %h HE
      imod Hcl $$ %res %st' %h HE with -
      imodintro; itrivial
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
private theorem tcpLis_serveFinal (t : Loc) (lv : w64) (x : GoInterface) (la : GoString) (P Q : GoString → Proto GF) (A : IProp GF) :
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
      lisServe (interface.mkOk (go.GoType.PointerType net.TCPListener.ty) #t) (tcpAcceptedFinal la P Q) ∗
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
      · imod rdlShared_alloc _ _ _ $$ Hrdl with ⟨%γn, %m0, #Hrdl, HD⟩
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
        unfold tcpAcceptedFinal
        iexists a, cn, tc, la', ra
        iframe Hca
        isplitr
        · ipureintro; exact Ha
        isplitr
        · ipureintro; rfl
        unfold netConnFinalOk
        iexists ⟨go.GoType.PointerType net.TCPConn.ty, #tc⟩, rdlD (hG := hG) γn, rdlS (hG := hG) γn, tcpRd (hG := hG) m0 cn (P a)
        iframe Hsend Hfr HD
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply connAt_connMethodsOk $$ [$Hca $His $Hrdl]
        isplitr
        · iapply connAt_connDeadlineFinal $$ [$Hca $Hrdl]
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

/-- `tcpLis_serveFinal`, without `connDeadlineFinal`. Private as it is. -/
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
  iintro H
  icases tcpLis_serveFinal t lv x la P Q A $$ H with ⟨Hl, #Hc⟩
  iframe Hc
  iapply lisServe_mono $$ [$Hl]
  iintro !> %c Hc'
  imodintro
  iapply tcpAcceptedFinal_plain $$ Hc'

/-- **An open listener of the network, shared**: the right to serve it, and the fact any thread closes it with. The
protocols of the addresses it takes are set (at an address `la`, `la`'s alone). -/
theorem netListenerOpenOn_lisServeFinal (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    netListenerOpenOn (hG := hG) l la ∗
        □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)) ⊢
      |={⊤}=> lisServe l (tcpAcceptedFinal la P Q) ∗ lisClosable l := by
  unfold netListenerOpenOn
  iintro ⟨⟨%hX, %t, %lv, %x, %hl, #Hla, Hlis, #Hon⟩, #HP⟩
  subst hl
  imod lisInv_alloc _ _ lv la true $$ Hlis with #Hinv
  imod ghostVar_alloc (GF := GF) () with ⟨%γ, Hγ⟩
  imodintro
  iapply tcpLis_serveFinal t lv x la P Q (ghostVar γ 1 ())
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

/-- `netListenerOpenOn_lisServeFinal`, without `connDeadlineFinal`. -/
theorem netListenerOpenOn_lisServe (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF) :
    netListenerOpenOn (hG := hG) l la ∗
        □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)) ⊢
      |={⊤}=> lisServe l (tcpAccepted la P Q) ∗ lisClosable l := by
  iintro H
  imod netListenerOpenOn_lisServeFinal l la P Q $$ H with ⟨Hl, #Hc⟩
  imodintro
  iframe Hc
  iapply lisServe_mono $$ [$Hl]
  iintro !> %c Hc'
  imodintro
  iapply tcpAcceptedFinal_plain $$ Hc'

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
