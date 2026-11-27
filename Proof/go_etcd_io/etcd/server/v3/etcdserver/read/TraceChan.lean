/-
**A bag channel its one sender closes** (pr-nocrash/etcd-22242: etcd-io/etcd#22242's read loop hands
its slow traces to a logging goroutine over `traceC := make(chan *traceutil.Trace, 1)`, sends on it
only with a non-blocking `select`, and closes it, `defer close(traceC)`, when it returns; the
goroutine ranges over it).

Perennial's bag idiom (`Perennial/Golang/Theory/Chan/Idioms/Bag.lean`: every value sent carries
`P v`, the receiver gets it) is stated for a channel never closed (its invariant is `False` at
`.Closed`); its MPMC idiom closes, but has no non-blocking send. This file states the bag with a
close, without changing Perennial: the sender holds an exclusive token (`traceChanTok`), which the
close moves into the invariant, so a send or a second close on the closed channel meets the token
twice. The receiver of a closed and drained channel gets `ok = false` and nothing.
-/
module

public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {V : Type} [Pos.Countable V] [ZeroVal V] [TypedPointsto (GF := GF) V] {t : go.GoType}
  [IntoValTyped (GF := GF) V t]

/-- The sender's right to send and to close (exclusive). -/
def traceChanTok (γt : GName) : IProp GF := dghostVar γt (DFrac.own 1) ()

theorem traceChanTok_excl (γt : GName) :
    ⊢ traceChanTok (GF := GF) γt -∗ traceChanTok γt -∗ False := by
  unfold traceChanTok
  iintro H1 H2
  ihave %Hv := dghostVar_valid_2 γt () (DFrac.own 1) () (DFrac.own 1) $$ H1 H2
  exact absurd Hv.1 (dfrac_own_one_op_invalid _)

/-- The invariant: the bag's, and at `.Closed` the sender's token. -/
def traceChanInv (γ : ChanNames) (γt : GName) (P : V → IProp GF) : IProp GF :=
  iprop(∃ (s : ChanState V), ownChan γ V s ∗
    (match s with
     | .Idle => iprop(True)
     | .SndPending v => P v
     | .SndCommit v => P v
     | .Buffered vs => iprop([∗list] v ∈ vs, P v)
     | .Closed vs => iprop(traceChanTok γt ∗ [∗list] v ∈ vs, P v)
     | _ => iprop(True)))

def isTraceChan (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF) : IProp GF :=
  iprop(isChan ch γ V ∗ inv nroot (traceChanInv γ γt P))

instance isTraceChan_pers (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF) :
    Persistent (isTraceChan γ γt ch P) := by
  unfold isTraceChan; infer_instance

theorem start_traceChan (P : V → IProp GF) (ch : Loc) (γ : ChanNames) :
    ⊢ isChan ch γ V -∗ ownChan γ V (.Buffered []) ={⊤}=∗
      ∃ γt, isTraceChan γ γt ch P ∗ traceChanTok γt := by
  iintro #Hch Hoc
  imod dghostVar_alloc (GF := GF) () with ⟨%γt, Htok⟩
  imod inv_alloc nroot ⊤ (traceChanInv γ γt P) $$ [Hoc] with #Hinv
  · inext
    unfold traceChanInv
    iexists .Buffered []
    iframe
    dsimp only
    iapply BigSepL.bigSepL_nil.2; iempintro
  imodintro
  iexists γt
  unfold isTraceChan traceChanTok
  iframe #
  iexact Htok

theorem traceChan_is_chan (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF) :
    ⊢ isTraceChan γ γt ch P -∗ isChan ch γ V := by
  unfold isTraceChan
  iintro ⟨$, -⟩

/-- A receive: a value with its `P`, or (closed and drained) `ok = false` and nothing. -/
theorem traceChan_recv_au (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF)
    (Φ : V → Bool → IProp GF) :
    ⊢ £ 1 ∗ £ 1 -∗ isTraceChan γ γt ch P -∗
      (▷ ((∀ v, P v -∗ Φ v true) ∧ Φ (zero_val V) false)) -∗ recvAu γ V Φ := by
  unfold isTraceChan recvAu
  iintro ⟨Hlc1, Hlc2⟩ ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc1 Hi with Hi
  unfold traceChanInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  rcases s with (_ | ⟨v0, buff'⟩) | _ | v | _ | _ | _ | (_ | ⟨v0, buff'⟩)
  all_goals dsimp only
  case Buffered.cons =>
    iintro Hoc
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Buffered buff'; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HP
  case Closed.nil =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi] with -
    · inext; iexists .Closed []; dsimp only; iframe
    imodintro
    icases HΦ with ⟨-, HΦ⟩
    iexact HΦ
  case Closed.cons =>
    iintro Hoc
    icases Hi with ⟨Htok, Hi⟩
    icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
    imod Hmask with -
    imod Hclose $$ [Hoc Htok Hi] with -
    · inext; iexists .Closed buff'; dsimp only; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ HP
  case Idle =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvPending; iframe
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later (E := ⊤ \ ↑nroot) $$ Hlc2 Hi with Hi
    icases Hi with ⟨%s, Hoc1, Hi⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists s
    iframe Hoc1
    rcases s with _ | _ | _ | _ | v | _ | (_ | ⟨_, _⟩)
    all_goals dsimp only
    case SndCommit =>
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc] with -
      · inext; iexists .Idle; iframe
      imodintro
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ $$ Hi
    case Closed.nil =>
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc Hi] with -
      · inext; iexists .Closed []; dsimp only; iframe
      imodintro
      icases HΦ with ⟨-, HΦ⟩
      iexact HΦ
    all_goals itrivial
  case SndPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc] with -
    · inext; iexists .RcvCommit; iframe
    imodintro
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ $$ Hi
  all_goals itrivial

/-- A non-blocking send (a `select` send case with a `default`) by the token's holder, with `Φ` now:
a send that completes hands `P v` to the invariant; the closed channel meets the token. -/
theorem traceChan_nb_send_au (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF) (v : V)
    (Φ : IProp GF) :
    ⊢ isTraceChan γ γt ch P -∗ traceChanTok γt -∗ P v -∗ (traceChanTok γt -∗ Φ) -∗
      nonblockingSendAuInner γ v Φ := by
  unfold isTraceChan nonblockingSendAuInner
  iintro ⟨#Hch, #Hinv⟩ Htok HP HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold traceChanInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iexists s
  iframe Hoc0
  rcases s with buff | _ | _ | _ | _ | _ | _
  all_goals dsimp only
  case Buffered =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi HP] with -
    · inext; iexists .Buffered (buff ++ [v])
      dsimp only
      iframe Hoc
      iapply BigSepL.bigSepL_append.2
      iframe Hi
      iapply BigSepL.bigSepL_singleton.2
      iexact HP
    imodintro
    iapply HΦ $$ Htok
  case RcvPending =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc HP] with -
    · inext; iexists .SndCommit v; iframe
    imodintro
    iapply HΦ $$ Htok
  case Closed =>
    icases Hi with ⟨Htok', -⟩
    iapply traceChanTok_excl $$ Htok Htok'
  all_goals itrivial

/-- The close, by the token's holder, who gives it up. -/
theorem traceChan_close_au (γ : ChanNames) (γt : GName) (ch : Loc) (P : V → IProp GF)
    (Φ : IProp GF) :
    ⊢ isTraceChan γ γt ch P -∗ traceChanTok γt -∗ Φ -∗ closeAu γ V Φ := by
  unfold isTraceChan closeAu
  iintro ⟨#Hch, #Hinv⟩ Htok HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold traceChanInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iexists s
  iframe Hoc0
  rcases s with buff | _ | _ | _ | _ | _ | _
  all_goals dsimp only
  case Buffered =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi Htok] with -
    · inext; iexists .Closed buff
      dsimp only
      iframe
    imodintro
    iexact HΦ
  case Idle =>
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Htok] with -
    · inext; iexists .Closed []
      dsimp only
      iframe
      iapply BigSepL.bigSepL_nil.2; iempintro
    imodintro
    iexact HΦ
  case Closed =>
    icases Hi with ⟨Htok', -⟩
    iapply traceChanTok_excl $$ Htok Htok'
  all_goals itrivial

end proof

end EtcdGrove
end Perennial
