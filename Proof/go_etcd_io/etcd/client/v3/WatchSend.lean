/-
**The watch stream's send queues** (etcd#21065, 2026-11-28): since the PR, `run` no longer sends
on the gRPC stream; it enqueues its requests on two buffered channels (`sendCreatec`, creates;
`sendBestEffortc`, cancels and progress requests, dropped when full), which `sendLoop` drains to
the stream, in an order of its `select`'s choosing. What `run` and `sendLoop` share:

* the channels, each a **closable bag** (`isCBag`): its elements carry `sendMsgP`, the producer
  (`run`) holds the right to send and to close it (`cbagOpen`), the consumer gets an element or,
  once closed and drained, nothing;
* the **enqueue list** (`γq`, a mono list of `(m, γe)`): every request `run` asked to send, in
  order, each with the name `γe` of its registration (`none` until sent, then the up position it
  was sent at, persistent); `run`'s model indexes this list (`RunSt.L`), as it indexed the up queue
  before the PR;
* the **send invariant** (`sendInv`): the up queue's sender token (the gRPC stream's, which
  `sendLoop` updates at the commit of each `Send`, `cliSendAuIs`) and, for each up position `w`,
  the enqueue index `e` it came from (`τAt γq e w`). A response the server says answers the
  request at `w` answers `run`'s request `e` (`sendH_lookup`).

`sendH V G γs γq L` is `run`'s side while a stream is open (the fields' halves, the channels'
producer rights, the enqueue list at `L`, `sendWg` with `sendLoop` added); `sendIdle G` between
streams (the fields whole, `sendWg` at `0`); `sendClosed G` after `errc` closed both channels,
before `sendWg.Wait()`.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
public import Perennial.Proof.sync

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3

namespace client

section cbag
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The namespace of the send queues' channel invariants. -/
abbrev sendQN : Namespace := nroot.@"watchSendQ"

/-- **A closable bag's invariant**: a buffered channel of requests, each element with `P`; once
closed, its producer's right (`γo`) is inside. -/
def cbagInv (γ : ChanNames) (P : Loc → IProp GF) (γo : GName) : IProp GF :=
  iprop(∃ s : ChanState Loc, ownChan γ Loc s ∗
    match s with
    | .Buffered vs => [∗list] v ∈ vs, P v
    | .Closed vs => ([∗list] v ∈ vs, P v) ∗ dghostVar γo (DFrac.own 1) ()
    | _ => iprop(False))

/-- **A closable bag** (persistent). -/
def isCBag (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) : IProp GF :=
  iprop(isChan ch γ Loc ∗ inv sendQN (cbagInv γ P γo))

instance isCBag_persistent (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) :
    Persistent (isCBag γ ch P γo) := by
  unfold isCBag; infer_instance

/-- **The producer's right** to send on, and to close, a closable bag. -/
def cbagOpen (γo : GName) : IProp GF := dghostVar γo (DFrac.own 1) ()

theorem cbagOpen_excl (γo : GName) : cbagOpen (GF := GF) γo ∗ cbagOpen γo ⊢ False := by
  unfold cbagOpen
  iintro ⟨H1, H2⟩
  ihave %Hbad := dghostVar_valid_2 γo _ _ _ _ $$ H1 H2
  exfalso
  have h := DFrac.valid_own_op Hbad.1
  exact absurd h (by decide)

theorem start_cbag (P : Loc → IProp GF) (ch : Loc) (γ : ChanNames) :
    isChan ch γ Loc ∗ ownChan γ Loc (.Buffered []) ⊢ |={⊤}=> ∃ γo, isCBag γ ch P γo ∗ cbagOpen γo := by
  iintro ⟨#Hch, Hoc⟩
  imod dghostVar_alloc (GF := GF) () with ⟨%γo, Ho⟩
  imod inv_alloc sendQN ⊤ (cbagInv γ P γo) $$ [Hoc] with #Hinv
  · inext
    unfold cbagInv
    iexists .Buffered []
    iframe Hoc
    dsimp only
    iapply BigSepL.bigSepL_nil.2; iempintro
  imodintro
  iexists γo
  unfold isCBag cbagOpen
  iframe
  iframe #

/-- `start_cbag` at `make2`'s state of a channel of capacity `c > 0`. -/
theorem start_cbag' (P : Loc → IProp GF) (ch : Loc) (γ : ChanNames) (c : w64) (hc : c ≠ W64 0) :
    isChan ch γ Loc ∗ ownChan γ Loc (if c = W64 0 then ChanState.Idle else ChanState.Buffered []) ⊢
      |={⊤}=> ∃ γo, isCBag γ ch P γo ∗ cbagOpen γo := by
  rw [if_neg hc]; exact start_cbag P ch γ

theorem isCBag_is_chan (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) :
    isCBag (GF := GF) γ ch P γo ⊢ isChan ch γ Loc := by
  unfold isCBag
  iintro ⟨$, -⟩

/-- **A blocking send** (a `select`'s send case): the element enqueued, the right kept. -/
theorem cbag_send_au (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) (v : Loc)
    (Φ : IProp GF) :
    ⊢ £ 1 -∗ isCBag γ ch P γo -∗ cbagOpen γo -∗ P v -∗ ▷ (cbagOpen γo -∗ Φ) -∗ sendAu γ v Φ := by
  unfold isCBag sendAu
  iintro Hlc1 ⟨#Hch, #Hinv⟩ Ho HP HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑sendQN) $$ Hlc1 Hi with Hi
  unfold cbagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  cases s with
  | Buffered buff =>
    dsimp only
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
    iapply HΦ $$ Ho
  | Closed buff =>
    dsimp only
    icases Hi with ⟨-, Ho'⟩
    iexfalso
    iapply cbagOpen_excl γo $$ [Ho Ho']
    unfold cbagOpen; iframe
  | _ => dsimp only; iexfalso; iexact Hi

/-- **A non-blocking send** (a `select`'s send case with a `default`). -/
theorem cbag_nb_send_au (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) (v : Loc)
    (Φ : IProp GF) :
    ⊢ £ 1 -∗ isCBag γ ch P γo -∗ cbagOpen γo -∗ P v -∗ ▷ (cbagOpen γo -∗ Φ) -∗
      nonblockingSendAuInner γ v Φ := by
  unfold isCBag nonblockingSendAuInner
  iintro Hlc1 ⟨#Hch, #Hinv⟩ Ho HP HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑sendQN) $$ Hlc1 Hi with Hi
  unfold cbagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  cases s with
  | Buffered buff =>
    dsimp only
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
    iapply HΦ $$ Ho
  | Closed buff =>
    dsimp only
    icases Hi with ⟨-, Ho'⟩
    iexfalso
    iapply cbagOpen_excl γo $$ [Ho Ho']
    unfold cbagOpen; iframe
  | _ => dsimp only; iexfalso; iexact Hi

/-- **A receive** (a `select`'s receive case): an element with `P`, or, closed and drained,
nothing. -/
theorem cbag_recv_au (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName)
    (Φ : Loc → Bool → IProp GF) :
    ⊢ £ 1 -∗ isCBag γ ch P γo -∗ ▷ (∀ v ok, (if ok then P v else iprop(True)) -∗ Φ v ok) -∗
      recvAu γ Loc Φ := by
  unfold isCBag recvAu
  iintro Hlc1 ⟨#Hch, #Hinv⟩ HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑sendQN) $$ Hlc1 Hi with Hi
  unfold cbagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  cases s with
  | Buffered buff =>
    cases buff with
    | nil =>
      dsimp only
      iclear HΦ
      itrivial
    | cons v rest =>
      dsimp only
      iintro Hoc
      icases BigSepL.bigSepL_cons.1 $$ Hi with ⟨HP, Hi⟩
      imod Hmask with -
      imod Hclose $$ [Hoc Hi] with -
      · inext; iexists .Buffered rest; dsimp only; iframe
      imodintro
      iapply HΦ
      simp only [↓reduceIte]
      iexact HP
  | Closed buff =>
    cases buff with
    | nil =>
      dsimp only
      iintro Hoc
      imod Hmask with -
      imod Hclose $$ [Hoc Hi] with -
      · inext; iexists .Closed []; dsimp only; iframe
      imodintro
      iapply HΦ
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    | cons v rest =>
      dsimp only
      icases Hi with ⟨Hl, Ho⟩
      iintro Hoc
      icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨HP, Hl⟩
      imod Hmask with -
      imod Hclose $$ [Hoc Hl Ho] with -
      · inext; iexists .Closed rest; dsimp only; iframe
      imodintro
      iapply HΦ
      simp only [↓reduceIte]
      iexact HP
  | _ => dsimp only; iexfalso; iexact Hi

/-- **Closing a closable bag** gives up the producer's right. -/
theorem cbag_close_au (γ : ChanNames) (ch : Loc) (P : Loc → IProp GF) (γo : GName) (Φ : IProp GF) :
    ⊢ £ 1 -∗ isCBag γ ch P γo -∗ cbagOpen γo -∗ ▷ Φ -∗ closeAu γ Loc Φ := by
  unfold isCBag closeAu cbagOpen
  iintro Hlc1 ⟨#Hch, #Hinv⟩ Ho HΦ
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later (E := ⊤ \ ↑sendQN) $$ Hlc1 Hi with Hi
  unfold cbagInv
  icases Hi with ⟨%s, Hoc0, Hi⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists s
  iframe Hoc0
  cases s with
  | Buffered buff =>
    dsimp only
    iintro Hoc
    imod Hmask with -
    imod Hclose $$ [Hoc Hi Ho] with -
    · inext; iexists .Closed buff
      dsimp only
      iframe
    imodintro
    iexact HΦ
  | Closed buff =>
    dsimp only
    icases Hi with ⟨-, Ho'⟩
    iexfalso
    iapply cbagOpen_excl γo $$ [Ho Ho']
    unfold cbagOpen; iframe
  | _ => dsimp only; iexfalso; iexact Hi

/-- **`close(ch)`** of a closable bag, by its producer. -/
theorem wp_cbag_close {ty : go.GoType} {dir : go.ChanDir}
    [ty ↓u go.ChannelType dir (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.WatchRequest.ty)]
    (ch : Loc) (γ : ChanNames) (P : Loc → IProp GF) (γo : GName) :
    {{ isCBag γ ch P γo ∗ cbagOpen γo }}
      (App (Val #(functions go.close [ty])) (Val #ch))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hb, Ho⟩ HΦ
  ihave #His := isCBag_is_chan γ ch P γo $$ Hb
  iapply chan.wp_close (ct := ty) (V := Loc) ch γ $$ His
  iintro ⟨Hlc, -⟩
  iapply cbag_close_au γ ch P γo _ $$ Hlc Hb Ho
  inext
  iapply HΦ
  itrivial

end cbag

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- An element of the enqueue list: the request and the name of its registration. -/
abbrev QE : Type := v3rpc.WatchReqM × GName

/-- The `e`th request `run` enqueued is `m`, registered at `γe` (persistent). -/
def qAt (γq : GName) (e : Nat) (m : v3rpc.WatchReqM) (γe : GName) : IProp GF :=
  monoListIdxOwn γq e ((m, γe) : QE)

instance qAt_persistent (γq : GName) (e : Nat) (m : v3rpc.WatchReqM) (γe : GName) :
    Persistent (qAt (GF := GF) γq e m γe) := by
  unfold qAt; infer_instance

/-- **The `e`th request `run` enqueued was sent at the up position `w`** (persistent). -/
def τAt (γq : GName) (e w : Nat) : IProp GF :=
  iprop(∃ (m : v3rpc.WatchReqM) (γe : GName), qAt γq e m γe ∗
    dghostVar γe DFrac.discard (some w : Option Nat))

instance τAt_persistent (γq : GName) (e w : Nat) : Persistent (τAt (GF := GF) γq e w) := by
  unfold τAt; infer_instance

/-- An enqueued request is sent at one position at most. -/
theorem τAt_agree (γq : GName) (e w w' : Nat) :
    τAt (GF := GF) γq e w ∗ τAt γq e w' ⊢ ⌜w = w'⌝ := by
  unfold τAt qAt
  iintro ⟨⟨%m, %γe, #Hq, #Hv⟩, ⟨%m', %γe', #Hq', #Hv'⟩⟩
  ihave %Heq := mono_list_idx_agree γq e ((m, γe) : QE) ((m', γe') : QE) $$ Hq Hq'
  cases Heq
  ihave %Hw := dghostVar_agree γe (some w : Option Nat) _ (some w') _ $$ Hv Hv'
  ipureintro
  cases Hw; rfl

/-- **The send invariant**: the up queue `W` (its sender's token) and, for each position, the
enqueued request it came from. -/
def sendInv (γs : StreamNames) (γq : GName) : IProp GF :=
  iprop(∃ W : List v3rpc.WatchReqM, cliSendTok (Req := v3rpc.pbWatchRequest) γs W ∗
    [∗list] w ↦ m ∈ W, ∃ (e : Nat) (γe : GName), qAt γq e m γe ∗
      dghostVar γe DFrac.discard (some w : Option Nat))

instance sendInv_timeless (γs : StreamNames) (γq : GName) : Timeless (sendInv (GF := GF) γs γq) := by
  unfold sendInv cliSendTok qAt; infer_instance

/-- The namespace of the send invariant. -/
abbrev sendN : Namespace := nroot.@"watchSend"

/-- **What an element of a send queue carries**: the request (`toPB`'s message, its client
content, its size bound), its enqueue index and its registration, not yet sent. -/
def sendMsgP (V : WEnv GF) (γq : GName) (req : Loc) : IProp GF :=
  iprop(∃ (m : v3rpc.WatchReqM) (e : Nat) (γe : GName), v3rpc.watchReqSend req m ∗
    ⌜v3rpc.watchReqWireLen m < grpcMsgMax⌝ ∗ □ watchUpW V 0 m ∗ qAt γq e m γe ∗
    dghostVar γe (DFrac.own 1) (none : Option Nat))

/-- The stream's send queue fields, at the fraction `q`. -/
def sendFields (G : WgsPrm GF) (q : DFrac) (cc cb : Loc) : IProp GF :=
  iprop(wgsF G.wgs go!"sendCreatec" ↦{q} cc ∗ wgsF G.wgs go!"sendBestEffortc" ↦{q} cb)

/-- What `sendLoop`'s goroutine gives back at its `sendWg.Done()`: its halves of the fields. -/
def sendLoopRes (G : WgsPrm GF) (cc cb : Loc) : IProp GF :=
  sendFields G (DFrac.own (1 : Qp).half) cc cb

/-- **`run`'s side of the send queues while a stream is open** (enqueued `L`). -/
def sendH (V : WEnv GF) (G : WgsPrm GF) (γs : StreamNames) (γq : GName)
    (L : List v3rpc.WatchReqM) : IProp GF :=
  iprop(∃ (cc cb : Loc) (γcc γcb : ChanNames) (oc ob : GName) (Eg : List QE),
    sendFields G (DFrac.own (1 : Qp).half) cc cb ∗
    sync.join.ownAdder (wgsF G.wgs go!"sendWg") (W32 1) (sendLoopRes G cc cb) ∗
    ⌜Eg.map Prod.fst = L⌝ ∗ monoListAuthOwn γq 1 Eg ∗
    inv sendN (sendInv γs γq) ∗
    isCBag γcc cc (sendMsgP V γq) oc ∗ cbagOpen oc ∗
    isCBag γcb cb (sendMsgP V γq) ob ∗ cbagOpen ob)

/-- **`run`'s side between streams**: the fields whole, `sendWg` with nothing added. -/
def sendIdle (G : WgsPrm GF) : IProp GF :=
  iprop(∃ (cc cb : Loc), sendFields G (DFrac.own 1) cc cb ∗
    sync.join.ownAdder (wgsF G.wgs go!"sendWg") (W32 0) iprop(True))

/-- **`run`'s side once both queues are closed**, before `sendWg.Wait()`. -/
def sendClosed (G : WgsPrm GF) : IProp GF :=
  iprop(∃ (cc cb : Loc), sendFields G (DFrac.own (1 : Qp).half) cc cb ∗
    sync.join.ownAdder (wgsF G.wgs go!"sendWg") (W32 1) (sendLoopRes G cc cb))

/-- **An answered request's token** (`run`'s, per enqueue index `e`): the server's answer token
of the up position `e` was sent at. -/
def ansE (γs : StreamNames) (γq : GName) (e : Nat) : IProp GF :=
  iprop(∃ (w : Nat) (r : v3rpc.WRun GF), τAt γq e w ∗ streamAuxIs γs (v3rpc.auxOf r) ∗
    v3rpc.ansTok r.γa w)

/-- A queued substream's create at the enqueue index `si`, if any. -/
def upAtOpt (γq : GName) (si : Option Nat) (c : v3rpc.CreateReqM) : IProp GF :=
  match si with
  | some i => iprop(∃ γe : GName, qAt γq i (.create c) γe)
  | none => iprop(True)

instance upAtOpt_persistent (γq : GName) (si : Option Nat) (c : v3rpc.CreateReqM) :
    Persistent (upAtOpt (GF := GF) γq si c) := by
  unfold upAtOpt; split <;> infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **`sendLoop`'s commit** (the accessor of `cliSendAuIs`): the request appended to the up queue,
its registration set to its up position. -/
theorem sendInv_au (V : WEnv GF) (γs : StreamNames) (γq : GName) (m : v3rpc.WatchReqM) (e : Nat)
    (γe : GName) :
    inv sendN (sendInv γs γq) ∗ □ watchUpW V 0 m ∗ qAt γq e m γe ∗
      dghostVar γe (DFrac.own 1) (none : Option Nat) ⊢
    |={⊤,∅}=> ∃ L : List v3rpc.WatchReqM, cliSendTok (Req := v3rpc.pbWatchRequest) γs L ∗
      watchUpW V L.length m ∗
      (cliSendTok (Req := v3rpc.pbWatchRequest) γs (L ++ [m]) ={∅,⊤}=∗ iprop(True)) := by
  iintro ⟨#Hinv, #Hup, #Hq, Hreg⟩
  imod inv_acc (E := ⊤) (show ↑sendN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  unfold sendInv
  icases Hi with ⟨%W, Htok, Hl⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists W
  iframe Htok
  isplitr
  · have h : watchUpW V W.length m = watchUpW V 0 m := rfl
    rw [h]; iexact Hup
  iintro Htok
  imod Hmask with -
  imod dghostVar_update (some W.length) γe none $$ Hreg with Hreg
  imod dghostVar_persist γe 1 (some W.length) $$ Hreg with #Hreg
  iapply Hclose
  inext
  iexists W ++ [m]
  iframe Htok
  iapply BigSepL.bigSepL_append.2
  iframe Hl
  iapply BigSepL.bigSepL_singleton.2
  iexists e, γe
  iframe Hq
  rw [Nat.zero_add]
  iexact Hreg

/-- `sendWg` after its one `Add(1)`. -/
theorem ownAdder_01 (wg : Loc) (P : IProp GF) :
    sync.join.ownAdder (GF := GF) wg (W32 0 + W32 1) iprop(True ∗ P) ⊢ sync.join.ownAdder wg (W32 1) P := by
  rw [show (W32 0 + W32 1 : w32) = W32 1 from by decide]
  iintro H
  iapply (sync.join.ownAdder_wand P _ _ _) $$ [] H
  iintro ⟨-, H⟩; iexact H

/-- A request at an enqueue index is the model's. -/
theorem sendH_qAt (V : WEnv GF) (G : WgsPrm GF) (γs : StreamNames) (γq : GName)
    (L : List v3rpc.WatchReqM) (e : Nat) (m : v3rpc.WatchReqM) (γe : GName) :
    sendH V G γs γq L ∗ qAt γq e m γe ⊢ sendH V G γs γq L ∗ ⌜L[e]? = some m⌝ := by
  unfold sendH qAt
  iintro ⟨⟨%cc, %cb, %γcc, %γcb, %oc, %ob, %Eg, Hf, Hwg, %HEg, Ha, Hrest⟩, #Hq⟩
  ihave %H := mono_list_auth_idx_lookup _ _ _ _ _ $$ Ha Hq
  isplitl
  · iexists cc, cb, γcc, γcb, oc, ob, Eg
    iframe
    ipureintro; exact HEg
  ipureintro
  rw [← HEg, List.getElem?_map, H]; rfl

/-- A queued substream's create is the model's. -/
theorem sendH_upAtOpt (V : WEnv GF) (G : WgsPrm GF) (γs : StreamNames) (γq : GName)
    (L : List v3rpc.WatchReqM) (i : Nat) (c : v3rpc.CreateReqM) :
    sendH V G γs γq L ∗ upAtOpt γq (some i) c ⊢ sendH V G γs γq L ∗ ⌜L[i]? = some (.create c)⌝ := by
  simp only [upAtOpt]
  iintro ⟨Hs, ⟨%γe, #Hq⟩⟩
  iapply sendH_qAt $$ [$Hs $Hq]

/-- **A response's request, in the model** (what `sendTok_lookup` was before the PR): the request
the server says it answers at the up position `w` is the model's at the enqueue index it came from. -/
theorem sendH_lookup (V : WEnv GF) (G : WgsPrm GF) (γs : StreamNames) (γq : GName)
    (L : List v3rpc.WatchReqM) (w : Nat) (r : v3rpc.WatchReqM) :
    sendH V G γs γq L ∗ v3rpc.upAtW γs w r ⊢
      |={⊤}=> sendH V G γs γq L ∗ ∃ e : Nat, τAt γq e w ∗ (∃ γe : GName, qAt γq e r γe) ∗
        ⌜L[e]? = some r⌝ := by
  iintro ⟨Hs, #Hup⟩
  ihave #Hinv : iprop(inv sendN (sendInv γs γq)) $$ [Hs]
  · unfold sendH
    icases Hs with ⟨%cc, %cb, %γcc, %γcb, %oc, %ob, %Eg, -, -, -, -, #Hinv, -⟩
    iexact Hinv
  imod inv_acc (E := ⊤) (show ↑sendN ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  unfold sendInv
  icases Hi with ⟨%W, Htok, Hl⟩
  ihave %HW : iprop(⌜W[w]? = some r⌝) $$ [Htok]
  · unfold cliSendTok
    iunfold v3rpc.upAtW at Hup
    iapply (mono_list_auth_idx_lookup _ _ _ _ _) $$ Htok Hup
  ihave #He : iprop(∃ (e : Nat) (γe : GName), qAt γq e r γe ∗
      dghostVar γe DFrac.discard (some w : Option Nat)) $$ [Hl]
  · icases BigSepL.bigSepL_lookup_acc HW $$ Hl with ⟨H, -⟩
    iexact H
  imod Hclose $$ [Htok Hl] with -
  · inext
    iexists W
    iframe
  icases He with ⟨%e, %γe, #Hq, #Hv⟩
  ihave ⟨Hs, %HL⟩ := sendH_qAt V G γs γq L e r γe $$ [$Hs $Hq]
  imodintro
  iframe Hs
  iexists e
  isplitl
  · unfold τAt
    iexists r, γe
    iframe #
  isplitl
  · iexists γe; iexact Hq
  ipureintro; exact HL

/-- **The answered requests' tokens exclude a new answer of an answered one.** -/
theorem ansE_fresh (γs : StreamNames) (γq : GName) (ansd : List Nat) (e w : Nat)
    (r : v3rpc.WRun GF) :
    ([∗list] j ∈ ansd, ansE (GF := GF) γs γq j) ∗ τAt γq e w ∗ streamAuxIs γs (v3rpc.auxOf r) ∗
      v3rpc.ansTok r.γa w ⊢
      ⌜e ∉ ansd⌝ ∗ ([∗list] j ∈ ansd, ansE γs γq j) ∗ v3rpc.ansTok r.γa w := by
  iintro ⟨Hl, #Hτ, #Hax, Ht⟩
  by_cases hi : e ∈ ansd
  · icases BigSepL.bigSepL_mem_acc hi $$ Hl with ⟨H, -⟩
    unfold ansE
    icases H with ⟨%w', %r', #Hτ', #Hax', Ht'⟩
    ihave %Hw := τAt_agree γq e w w' $$ [$Hτ $Hτ']
    subst Hw
    ihave %He : iprop(⌜v3rpc.auxOf r = v3rpc.auxOf r'⌝) $$ []
    · iapply streamAuxIs_agree
      isplit
      · iexact Hax
      · iexact Hax'
    obtain ⟨-, -, -, hγ⟩ := v3rpc.auxOf_inj He
    irevert Ht'; rw [← hγ]; iintro Ht'
    iexfalso
    iapply v3rpc.ansTok_excl $$ [$Ht $Ht']
  · iframe; ipureintro; exact hi

end lemmas

end client
end EtcdGrove
end Perennial
