/-
**The goroutines of an `embed.Etcd`** (`server/embed/etcd.go`, `serve.go`; p2-su-start, 2026-12-24; Lean-first, no Rocq counterpart): the vocabulary
of `startHandler`, `errHandler`, `GetLogger` and `Err`, for the pieces of `StartEtcd` that start goroutines and for the reader of `Err()`.

* **The wait groups** (`ownGroup`, `Etcd.wg` and `serveCtx.wg`): their counter is bounded by the thread tokens of the goroutines added
  (`sync.tokJoinL`, `notes/bounds-plan.md`), so no premise counts the calls of `startHandler`. A goroutine's level-`0` token stays in the group until
  its `Done`; it runs with the others, `threadTokFrom 1`, and its own starts and borrowings use level `1`.
* **The error channel** (`isErrc`): any goroutine may send any error, with a share of the right to send (`errSend γ q`); whoever has all the
  shares back (`errSend γ 1`: `Close`, after `wg.Wait`) may close it. A receiver needs no right, and gets any error, or nil once it is closed.
* **The stop channel** (`isStopc`): closed or not, nothing is ever sent on it.
* **`etcdShared e c γ`** (persistent): what every goroutine of the `Etcd` at `e` reads of it, once `errc` is made and the configuration `c` is no
  longer written, and its server runs (`serverStopping`: `errHandler` asks it whether it is stopping, #102 item 6). `ownHandlers e γ`: the right to start handlers, `StartEtcd`'s, and then `Close`'s to wait for them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.LoggerMu
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Perennial.Proof.sync.WaitGroupTokJoinL
public import Perennial.Spec.sync.WaitGroup__Wait
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The ghost names of an `Etcd`'s goroutines. -/
structure embed.EtcdNames where
  /-- The error channel. -/
  errc : ChanNames
  /-- The shares of the right to send on it. -/
  send : GName
  /-- The pool of `loggerMu`'s reader slots. -/
  logger : GName

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

variable [package_sem : _root_.Perennial.sync.Assumptions]

/-! ### The wait groups -/

/-- **The right to start goroutines on the wait group `wg` and to wait for them**; those started so far leave `P` behind. -/
def embed.ownGroup (wg : Loc) (P : IProp GF) : IProp GF :=
  iprop(∃ n : Nat, sync.tokJoinL.ownAdder (nroot.@"embed.wg") 1 wg n P)

/-- A new wait group. The bound is on the machine's threads, not on the calls of `Add`. -/
theorem embed.ownGroup_init (wg : Loc) (Hb : threadBound GF ≤ 2 ^ 30) :
    wg ↦ (zeroValDef : _root_.Perennial.sync.WaitGroup) ⊢ |={⊤}=> embed.ownGroup (GF := GF) (hG := hG) wg iprop(True) := by
  iintro H
  imod sync.init_WaitGroup ((nroot.@"embed.wg").@"wg") wg $$ H with ⟨%γ, #Hwg, H1, H2⟩
  imod sync.tokJoinL.init (nroot.@"embed.wg") 1 wg γ ⊤ (by omega) $$ [H1 H2] with H
  · iframe Hwg H1 H2
  imodintro
  unfold embed.ownGroup
  iexists 0
  iexact H

theorem embed.ownGroup_wand (wg : Loc) (P P' : IProp GF) :
    ⊢ (P -∗ P') -∗ embed.ownGroup (hG := hG) wg P -∗ embed.ownGroup wg P' := by
  unfold embed.ownGroup
  iintro Hw ⟨%n, H⟩
  iexists n
  iapply sync.tokJoinL.ownAdder_wand P' _ 1 wg n P $$ Hw H

/-- `wg.Wait()`: what every goroutine started left. -/
theorem embed.ownGroup_Wait (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) (wg : Loc) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ embed.ownGroup wg P }}
      (App (Val (wg @!! go.GoType.PointerType _root_.Perennial.sync.WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); ▷ P ∗ embed.ownGroup wg iprop(True) }} := by
  wp_start_folded as Hg
  iunfold embed.ownGroup at Hg
  icases Hg with ⟨%n, Hg⟩
  wp_apply sync.tokJoinL.WaitGroup.wp_Wait_of wp_Wait (nroot.@"embed.wg") 1 wg n P $$ [$Hpkg $Hg] as ⟨HP, Hg⟩
  iapply HΦ
  iframe HP
  unfold embed.ownGroup
  iexists 0
  iexact Hg

/-! ### The error channel -/

/-- **A share of the right to send on the error channel**: while one is out, the channel is open. -/
def embed.errSend (γ : embed.EtcdNames) (q : Qp) : IProp GF := ghostVar γ.send q ()

/-- A share is two halves of it. -/
theorem embed.errSend_half (γ : embed.EtcdNames) (q : Qp) :
    embed.errSend (GF := GF) (hG := hG) γ q ⊣⊢ embed.errSend γ q.half ∗ embed.errSend γ q.half := by
  unfold embed.errSend; exact ghostVar_split_half γ.send q ()

/-- With every share in hand, no other is out. -/
theorem embed.errSend_all (γ : embed.EtcdNames) (q : Qp) :
    ⊢ embed.errSend (GF := GF) (hG := hG) γ 1 -∗ embed.errSend γ q -∗ False := by
  unfold embed.errSend
  iintro H1 H2
  ihave %h := ghostVar_valid_2 _ _ _ _ _ $$ H1 H2
  exfalso
  have h1 := h.1
  rw [Qp.le_iff, Qp.val_add, Qp.val_one] at h1
  have := q.2
  grind

/-- The error channel's invariant: closed only with every share of the right to send. -/
def embed.errcInv (γ : embed.EtcdNames) : IProp GF :=
  iprop(∃ s : ChanState GoInterface, ownChan γ.errc GoInterface s ∗
    match s with
    | .Closed _ => embed.errSend γ 1
    | _ => iprop(True))

/-- **`ch` is the error channel** (persistent; see the file header). -/
def embed.isErrc (ch : Loc) (γ : embed.EtcdNames) : IProp GF :=
  iprop(isChan ch γ.errc GoInterface ∗ inv (nroot.@"embed.errc") (embed.errcInv γ))

instance embed.isErrc_persistent (ch : Loc) (γ : embed.EtcdNames) : Persistent (embed.isErrc (hG := hG) ch γ) := by
  unfold embed.isErrc; infer_instance

theorem embed.isErrc_chan (ch : Loc) (γ : embed.EtcdNames) :
    embed.isErrc (GF := GF) (hG := hG) ch γ ⊢ isChan ch γ.errc GoInterface := by
  unfold embed.isErrc; iintro ⟨$, -⟩

/-- A send of any error, with a share. -/
theorem embed.errc_send_au (ch : Loc) (γ : embed.EtcdNames) (q : Qp) (err : GoInterface) (Φ : IProp GF) :
    ⊢ embed.isErrc (hG := hG) ch γ -∗ embed.errSend γ q -∗ (embed.errSend γ q -∗ Φ) -∗ sendAu γ.errc err Φ := by
  unfold embed.isErrc sendAu
  iintro ⟨-, #Hinv⟩ Hq HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold embed.errcInv at Hi
  icases Hi with ⟨%s, Hch, Hs⟩
  iexists s
  iframe Hch
  cases s
  case Closed d =>
    dsimp only
    iexfalso
    iapply embed.errSend_all $$ Hs Hq
  case Buffered b =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .Buffered (b ++ [err]); dsimp only; iframe Hch
    imodintro
    iapply HΦ $$ Hq
  case RcvPending =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .SndCommit err; dsimp only; iframe Hch
    imodintro
    iapply HΦ $$ Hq
  case Idle =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .SndPending err; dsimp only; iframe Hch
    imodintro
    unfold sendNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iunfold embed.errcInv at Hi
    icases Hi with ⟨%s, Hch, Hs⟩
    iexists s
    iframe Hch
    cases s
    case Closed d =>
      dsimp only
      iexfalso
      iapply embed.errSend_all $$ Hs Hq
    case RcvCommit =>
      dsimp only
      iintro Hch
      imod Hmask with -
      imod Hclose $$ [Hch] with -
      · inext; unfold embed.errcInv; iexists .Idle; dsimp only; iframe Hch
      imodintro
      iapply HΦ $$ Hq
    all_goals (dsimp only; itrivial)
  all_goals (dsimp only; itrivial)

/-- A receive: any error. -/
theorem embed.errc_recv_au (ch : Loc) (γ : embed.EtcdNames) (Φ : GoInterface → Bool → IProp GF) :
    ⊢ embed.isErrc (hG := hG) ch γ -∗ (∀ (err : GoInterface) (ok : Bool), Φ err ok) -∗ recvAu γ.errc GoInterface Φ := by
  unfold embed.isErrc recvAu
  iintro ⟨-, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold embed.errcInv at Hi
  icases Hi with ⟨%s, Hch, Hs⟩
  iexists s
  iframe Hch
  rcases s with (_ | ⟨v, b⟩) | _ | v | _ | v | _ | (_ | ⟨v, b⟩)
  case Idle =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .RcvPending; dsimp only; iframe Hch
    imodintro
    unfold recvNestedAu
    iapply ncfupd_of_fupd
    iinv Hinv with Hi Hclose
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iunfold embed.errcInv at Hi
    icases Hi with ⟨%s, Hch, Hs⟩
    iexists s
    iframe Hch
    rcases s with (_ | ⟨v, b⟩) | _ | v | _ | v | _ | (_ | ⟨v, b⟩)
    case SndCommit =>
      dsimp only
      iintro Hch
      imod Hmask with -
      imod Hclose $$ [Hch] with -
      · inext; unfold embed.errcInv; iexists .Idle; dsimp only; iframe Hch
      imodintro
      iapply HΦ
    case Closed.nil =>
      dsimp only
      iintro Hch
      imod Hmask with -
      imod Hclose $$ [Hch Hs] with -
      · inext; unfold embed.errcInv; iexists .Closed []; dsimp only; iframe Hch Hs
      imodintro
      iapply HΦ
    all_goals (dsimp only; itrivial)
  case SndPending =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .RcvCommit; dsimp only; iframe Hch
    imodintro
    iapply HΦ
  case Closed.nil =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hs] with -
    · inext; unfold embed.errcInv; iexists .Closed []; dsimp only; iframe Hch Hs
    imodintro
    iapply HΦ
  case Closed.cons =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hs] with -
    · inext; unfold embed.errcInv; iexists .Closed b; dsimp only; iframe Hch Hs
    imodintro
    iapply HΦ
  case Buffered.cons =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch] with -
    · inext; unfold embed.errcInv; iexists .Buffered b; dsimp only; iframe Hch
    imodintro
    iapply HΦ
  all_goals (dsimp only; itrivial)

/-- Closing it takes every share. -/
theorem embed.errc_close_au (ch : Loc) (γ : embed.EtcdNames) (Φ : IProp GF) :
    ⊢ embed.isErrc (hG := hG) ch γ -∗ embed.errSend γ 1 -∗ Φ -∗ closeAu γ.errc GoInterface Φ := by
  unfold embed.isErrc closeAu
  iintro ⟨-, #Hinv⟩ Hq HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iunfold embed.errcInv at Hi
  icases Hi with ⟨%s, Hch, Hs⟩
  iexists s
  iframe Hch
  cases s
  case Closed d =>
    dsimp only
    iexfalso
    iapply embed.errSend_all $$ Hs Hq
  case Buffered b =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hq] with -
    · inext; unfold embed.errcInv; iexists .Closed b; dsimp only; iframe Hch Hq
    imodintro
    iexact HΦ
  case Idle =>
    dsimp only
    iintro Hch
    imod Hmask with -
    imod Hclose $$ [Hch Hq] with -
    · inext; unfold embed.errcInv; iexists .Closed []; dsimp only; iframe Hch Hq
    imodintro
    iexact HΦ
  all_goals (dsimp only; itrivial)

/-- A new channel, empty and open, is an error channel, with every share of the right to send (`make(chan error, n)`, any `n`). -/
theorem embed.isErrc_init (ch : Loc) (γc : ChanNames) (γl : GName) (s : ChanState GoInterface) (hs : ∀ d, s ≠ .Closed d) :
    isChan ch γc GoInterface ∗ ownChan γc GoInterface s ⊢
      |={⊤}=> ∃ γ : embed.EtcdNames, ⌜γ.errc = γc ∧ γ.logger = γl⌝ ∗ embed.isErrc (GF := GF) (hG := hG) ch γ ∗ embed.errSend γ 1 := by
  iintro ⟨#Hch, Ho⟩
  imod ghostVar_alloc (GF := GF) () with ⟨%γs, Hs⟩
  imod inv_alloc (nroot.@"embed.errc") ⊤ (embed.errcInv (GF := GF) (hG := hG) ⟨γc, γs, γl⟩) $$ [Ho] with #Hinv
  · inext
    unfold embed.errcInv
    iexists s
    iframe Ho
    cases s
    case Closed d => exact absurd rfl (hs d)
    all_goals (dsimp only; itrivial)
  imodintro
  iexists ⟨γc, γs, γl⟩
  unfold embed.isErrc embed.errSend
  iframe Hch Hinv Hs
  ipureintro; exact ⟨rfl, rfl⟩

/-! ### The stop channel -/

/-- **`ch` is the stop channel** (persistent): open or closed, and nothing is sent on it. Its closer holds
`ownBroadcastChan ch _ True .Pending`. -/
def embed.isStopc (ch : Loc) : IProp GF := iprop(∃ γ : ChanNames, ownBroadcastChan ch γ iprop(True) .Unknown)

instance embed.isStopc_persistent (ch : Loc) : Persistent (embed.isStopc (hG := hG) ch) := by
  unfold embed.isStopc; infer_instance

/-- A new channel is one; the right to close it, once. -/
theorem embed.isStopc_init (ch : Loc) (γ : ChanNames) :
    isChan ch γ Unit ∗ ownChan γ Unit .Idle ⊢
      |={⊤}=> embed.isStopc (GF := GF) (hG := hG) ch ∗ ownBroadcastChan ch γ iprop(True) .Pending := by
  iintro ⟨#Hch, Ho⟩
  imod alloc_broadcast_chan iprop(True) γ ch $$ Hch Ho with H
  imodintro
  ihave #Hu := ownBroadcastChan_Unknown ch γ iprop(True) .Pending $$ H
  iframe H
  unfold embed.isStopc
  iexists γ
  iexact Hu

/-! ### The `Etcd` -/

/-- **The pool of `loggerMu`'s reader slots** (persistent): a level-`1` token borrows one for a call of `GetLogger`. -/
def embed.loggerPool (mu : Loc) (γ : GName) : IProp GF :=
  threadPool.isThreadPoolL (nroot.@"embed.logger") 1 γ (embed.loggerSlot mu)

instance embed.loggerPool_persistent (mu : Loc) (γ : GName) : Persistent (embed.loggerPool (hG := hG) mu γ) := by
  unfold embed.loggerPool; infer_instance

/-- From what `setupLogging` leaves; the owner keeps its own slot. -/
theorem embed.loggerPool_init (mu : Loc) (Hb : threadBound GF ≤ 2 ^ 30 - 1) :
    embed.ownLoggerMu (GF := GF) (hG := hG) mu ⊢ |={⊤}=> embed.loggerSlot mu ∗ ∃ γ : GName, embed.loggerPool mu γ := by
  unfold embed.loggerPool
  exact embed.ownLoggerMu_poolL mu _ 1 Hb

/-- **The channel that says that the server at `srv` is stopping** (persistent): `srv.StoppingNotify()`, closed or not. -/
def embed.serverStopping (srv : Loc) : IProp GF := iprop(∃ ch : Loc, srvStoppingAddr srv ↦□ ch ∗ stopChan ch)

instance embed.serverStopping_persistent (srv : Loc) : Persistent (embed.serverStopping (hG := hG) srv) := by
  unfold embed.serverStopping; infer_instance

/-- **What the goroutines of the `Etcd` at `e` read of it** (persistent; see the file header). -/
def embed.etcdShared (e : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : embed.EtcdNames) : IProp GF :=
  iprop("#Hcfg" ∷ (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦□ c ∗
    "#Hlg" ∷ zapLoggerOk c.logger' ∗ "#Hpool" ∷ embed.loggerPool c.loggerMu' γ.logger ∗
    "#Hstop" ∷ (∃ stopc : Loc, (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"stopc" e) ↦□ stopc ∗ embed.isStopc stopc) ∗
    "#Hserver" ∷ (∃ srv : Loc, (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"Server" e) ↦□ srv ∗ embed.serverStopping srv) ∗
    "#Herr" ∷ ∃ errc : Loc, (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"errc" e) ↦□ errc ∗ embed.isErrc errc γ)

instance embed.etcdShared_persistent (e : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : embed.EtcdNames) :
    Persistent (embed.etcdShared (hG := hG) e c γ) := by
  unfold embed.etcdShared; infer_instance

/-- **The right to start handlers of the `Etcd` at `e`**, with what remains of the right to send errors: every handler gets a share of it. -/
def embed.ownHandlers (e : Loc) (γ : embed.EtcdNames) : IProp GF :=
  iprop(∃ q : Qp, embed.errSend γ q ∗
    embed.ownGroup (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"wg" e) iprop(embed.errSend γ q -∗ embed.errSend γ 1))

theorem embed.ownHandlers_init (e : Loc) (γ : embed.EtcdNames) (Hb : threadBound GF ≤ 2 ^ 30) :
    (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"wg" e) ↦ (zeroValDef : _root_.Perennial.sync.WaitGroup) ∗ embed.errSend γ 1 ⊢
      |={⊤}=> embed.ownHandlers (GF := GF) (hG := hG) e γ := by
  iintro ⟨Hwg, Hs⟩
  imod embed.ownGroup_init _ Hb $$ Hwg with Hg
  imodintro
  unfold embed.ownHandlers
  iexists 1
  iframe Hs
  iapply embed.ownGroup_wand _ iprop(True) _ $$ [] Hg
  iintro - H
  iexact H

/-- **The new `Etcd` at `e` is shared**, once its server `srv` runs, `errc` is made and nothing writes its configuration any more. -/
theorem embed.etcdShared_init (e errc srv : Loc) (c : go_etcd_io.etcd.server.v3.embed.Config) (γ : embed.EtcdNames) (Hb : threadBound GF ≤ 2 ^ 30) :
    (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"cfg" e) ↦ c ∗ zapLoggerOk c.logger' ∗ embed.loggerPool c.loggerMu' γ.logger ∗
      (∃ stopc : Loc, (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"stopc" e) ↦ stopc ∗ embed.isStopc stopc) ∗
      ((structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"Server" e) ↦□ srv ∗ embed.serverStopping srv) ∗
      (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"errc" e) ↦ errc ∗ embed.isErrc errc γ ∗ embed.errSend γ 1 ∗
      (structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"wg" e) ↦ (zeroValDef : _root_.Perennial.sync.WaitGroup) ⊢
      |={⊤}=> embed.etcdShared (GF := GF) (hG := hG) e c γ ∗ embed.ownHandlers e γ := by
  iintro ⟨Hc, #Hlg, #Hpool, ⟨%stopc, Hs, #Hstop⟩, ⟨#Hsrv, #Hstg⟩, He, #Herr, Hsend, Hwg⟩
  ipersist Hc
  ipersist Hs
  ipersist He
  imod embed.ownHandlers_init e γ Hb $$ [$Hwg $Hsend] with Hh
  imodintro
  iframe Hh
  unfold embed.etcdShared
  simp only [named]
  iframe #

/-- `e.wg.Wait()`: every handler has returned, so the error channel can be closed (`embed.errc_close_au`). -/
theorem embed.ownHandlers_Wait (wp_Wait : sync.WaitGroup.Wait.spec (GF := GF) (hG := hG)) (e : Loc) (γ : embed.EtcdNames) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ embed.ownHandlers e γ }}
      (App (Val ((structFieldRef go_etcd_io.etcd.server.v3.embed.Etcd go!"wg" e) @!!
        go.GoType.PointerType _root_.Perennial.sync.WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); embed.errSend γ 1 }} := by
  wp_start_folded as Hh
  iunfold embed.ownHandlers at Hh
  icases Hh with ⟨%q, Hq, Hg⟩
  iapply wp_fupd
  wp_apply embed.ownGroup_Wait wp_Wait _ _ $$ [$Hpkg $Hg] as ⟨Hw, -⟩
  ihave H : ▷ embed.errSend γ 1 $$ [Hq Hw]
  · inext; iapply Hw $$ Hq
  unfold embed.errSend
  imod H with H
  imodintro
  iapply HΦ $$ H

end defs

end EtcdGrove
end Perennial
