/-
**One served connection** (#81 group S, stage A, "S3.2 proper": the design
`S32-DESIGN.md` §1.2 of the grpc track, zeldovich-proving-3): the per-connection invariant of the
grpc model's `serverTransport` (`models/grpc/model_transport.go`) and the vocabulary of its methods'
specs. Internal to grpc (not in `etc/api/grpc.txt`); definitions and proved laws, no axiom.

It is stated over the acceptor's protocol `Ps` (the end `true` of the connection `cn`), a
parameter, so that nothing here waits for `grpcAddrAt` to point at the call library's `grpcSrvP`
(W5): the wire's frames carry their facts only while `Ps = grpcSrvP Svc`.

* `srvWireLk Svc Ps cn γ` (`t.wmu`'s lock invariant): the acceptor's `sendTok` at the bytes written
  `W`, the half of the response counter `γ.dn` the writer keeps, and either the frames written since
  the preface (`W = settingsBytes ++ frames F`, each well formed, their facts at their positions,
  `srvFramesOk`; the position after them, while defined, is the counter), or the end closed
  (`endClosedLb`): the model's `write` closes the connection under `wmu` when a `Write` fails, so
  that nothing is ever appended after a partial frame (`write_acc_closed`).
* `srvConnLk t γ dch γd` (`t.mu`'s): `draining`, `closed`, the dispatched stream (its persistent
  handle `srvStreamH`, or `nil`; the reader's half of `γ.sp` says which), and the `done` channel,
  a broadcast channel closed exactly when `closed` is set (`Close`).
* `srvTransIs t Svc Ps sc γ` (persistent): the read-only fields of the served connection (`SrvConn`:
  the `*TCPConn`, its end and addresses, the peer's location, `maxRecv`, the stats handler), the
  `done` channel's receive side, and the two locks.
* `srvStreamH s` (persistent): a dispatched stream's queue, its cancel function (`cancelFnOk`), its
  state lock, and the one law `closeStream` uses: from a state other than `streamDone`, an end error
  (`srvEndErr`: a `connectionError` or a `*status.Error`, never `io.EOF`) may be queued and the state
  set to `streamDone`. What the queue's items and the state mean is the stream's (stage A's
  `operateHeaders`, §1.3-§1.4 of the design).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCallLib
public import Proof.google_golang_org.grpc.InvGrpcRecvQueue
public import Net.Proof.net.Base
import all Proof.google_golang_org.grpc.InvGrpcCallLib

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-! ## The frames' positions -/

/-- The responses a server frame pushes: one for a data frame. -/
def srvDataCount : SrvFrame → Nat
  | .data _ => 1
  | _ => 0

theorem srvFramesPos_snoc : ∀ (j : Nat) (F : List SrvFrame) (f : SrvFrame),
    srvFramesPos j (F ++ [f]) = (srvFramesPos j F).bind (srvFrameStep f)
  | j, [], f => by simp [srvFramesPos]
  | j, g :: F, f => by
    simp only [List.cons_append, srvFramesPos]
    cases srvFrameStep g j with
    | none => rfl
    | some j1 => exact srvFramesPos_snoc j1 F f

/-- The position after one more frame is the counter after its responses. -/
theorem srvFramesPos_snoc_dn (F : List SrvFrame) (f : SrvFrame) (dn : Nat)
    (h : ∀ j, srvFramesPos 0 F = some j → j = dn) :
    ∀ j, srvFramesPos 0 (F ++ [f]) = some j → j = dn + srvDataCount f := by
  intro j hj
  rw [srvFramesPos_snoc] at hj
  cases hp : srvFramesPos 0 F with
  | none => simp [hp] at hj
  | some j0 =>
    have := h j0 hp
    subst this
    rw [hp, Option.bind_some] at hj
    cases f <;> simp_all [srvFrameStep, srvDataCount]

/-- A frame's fact at a position, if there is one (none past a trailer or a reset). -/
def srvFrameOkOpt (Svc : GrpcSvc GF) (cn : Nat) : Option Nat → SrvFrame → IProp GF
  | some j, f => srvFrameOkAt Svc cn j f
  | none, _ => iprop(True)

instance srvFrameOkOpt_persistent (Svc : GrpcSvc GF) (cn : Nat) (o : Option Nat) (f : SrvFrame) :
    Persistent (srvFrameOkOpt Svc cn o f) := by
  cases o <;> dsimp only [srvFrameOkOpt] <;> infer_instance

/-- The facts of one more frame: the frame's own at the position after the others. -/
theorem srvFramesOk_snoc (Svc : GrpcSvc GF) (cn : Nat) :
    ∀ (j : Nat) (F : List SrvFrame) (f : SrvFrame),
      srvFramesOk Svc cn j F ∗ srvFrameOkOpt Svc cn (srvFramesPos j F) f ⊢
      srvFramesOk Svc cn j (F ++ [f]) := by
  intro j F
  induction F generalizing j with
  | nil =>
    intro f
    simp only [srvFramesPos, List.nil_append, srvFramesOk, srvFrameOkOpt]
    iintro ⟨-, #H⟩
    imodintro
    iframe H
    cases srvFrameStep f j <;> (dsimp only; itrivial)
  | cons g F ih =>
    intro f
    simp only [List.cons_append, srvFramesOk, srvFramesPos]
    rcases hs : srvFrameStep g j with _ | j1
    · simp only [Option.bind_none]
      iintro ⟨#H, -⟩
      iexact H
    · simp only [Option.bind_some]
      iintro ⟨#⟨H1, H2⟩, #Hf⟩
      imodintro
      iframe H1
      iapply ih j1 f
      iframe H2 Hf

/-- The server's protocol holds of its preface and well-formed frames with their facts. -/
theorem grpcSrvP_frames (Svc : GrpcSvc GF) (cn : Nat) (F : List SrvFrame) (hF : ∀ f ∈ F, srvFrameWf f) :
    srvFramesOk Svc cn 0 F ⊢ grpcSrvP Svc cn (settingsBytes ++ (F.map srvFrameBytes).flatten) := by
  unfold grpcSrvP
  iintro #H
  iright
  iexists F
  iframe H
  ipureintro; exact ⟨rfl, hF⟩


/-- **A served connection's ghost names**: the responses pushed (`dn`, halves: `wmu`'s invariant
and the stream's send side) and the dispatched stream (`sp`, halves: `t.mu`'s invariant and the
reader). -/
structure SrvConnNames where
  dn : GName
  sp : GName

/-- **A served connection's read-only facts** (`newServerTransport`'s arguments and what it built):
the connection `cn` whose acceptor's end (`true`) is the `*TCPConn` `c`, accepted at the address
`a`, with the addresses `la`, `ra`; the peer `peer`; `maxRecv`; the stats handler `stats`. -/
structure SrvConn where
  cn : Nat
  a : GoString
  c : Loc
  la : GoInterface
  ra : GoInterface
  peer : Loc
  maxRecv : w64
  stats : GoInterface

/-- The `net.Conn` a served connection holds: its `*TCPConn`. -/
abbrev SrvConn.conn (sc : SrvConn) : GoInterface :=
  interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #sc.c

/-- **The wire, under `t.wmu`** (see the module docstring). -/
def srvWireLk (Svc : GrpcSvc GF) (Ps : Proto GF) (cn : Nat) (γ : SrvConnNames) : IProp GF :=
  iprop(∃ (W : List w8) (dn : Nat),
    sendTok (Gg := hG.goose_globalGS) cn true Ps W ∗
    dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ∗
    ((∃ F : List SrvFrame, ⌜Ps = grpcSrvP Svc ∧ W = settingsBytes ++ (F.map srvFrameBytes).flatten ∧
          (∀ f ∈ F, srvFrameWf f) ∧ ∀ j, srvFramesPos 0 F = some j → j = dn⌝ ∗
        srvFramesOk Svc cn 0 F) ∨
     endClosedLb (Gg := hG.goose_globalGS) cn true))

/-- **A cancel function** (persistent): calling it returns, needing nothing (`context.WithCancel`'s
`cancel`, whose own premise is the caller's `□ PDone'`). -/
def cancelFnOk (cf : GoFunc) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #cf) (Val #())) {{ Φ }})

instance cancelFnOk_persistent (cf : GoFunc) : Persistent (cancelFnOk (GF := GF) cf) := by
  unfold cancelFnOk; infer_instance

/-- **An error a server stream may end with** (`closeStream`'s argument): a `connectionError` (the
connection failed or was closed) or a `*status.Error` (`contextErr`'s: canceled, deadline). Never
`io.EOF` (an `*errors.errorString`), which the queue carries only for the client's close. -/
def srvEndErr (err : GoInterface) : Prop :=
  (∃ d : GoString, err = interface.mkOk google_golang_org.grpc.connectionError.ty
      #(google_golang_org.grpc.connectionError.mk d)) ∨
  (∃ l : Loc, err = interface.mkOk
      (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #l)

/-- The queue item of a stream's end with the error `err` (`recvMsg{err: err}`). -/
def endItem (err : GoInterface) : google_golang_org.grpc.recvMsg :=
  { (zero_val google_golang_org.grpc.recvMsg) with err' := err }

/-- `s.mu`'s lock invariant: the state, and what it means (`E`, the stream's). -/
def srvStateLk (s : Loc) (E : w32 → IProp GF) : IProp GF :=
  iprop(∃ st : w32, structFieldRef google_golang_org.grpc.serverTransportStream go!"state" s ↦ st ∗
    E st)

/-- **A dispatched stream's persistent handle** (see the module docstring): its queue `q` with the
items' meaning `I`, its cancel function, its state lock with the state's meaning `E`, and the law
of `closeStream`'s step. -/
def srvStreamH (s : Loc) : IProp GF :=
  iprop(∃ (q : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF) (cf : GoFunc)
      (E : w32 → IProp GF),
    structFieldRef google_golang_org.grpc.serverTransportStream go!"recv" s ↦□ q ∗ isRecvQueue q I ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"cancel" s ↦□ cf ∗
      cancelFnOk cf ∗
    sync.isMutex (structFieldRef google_golang_org.grpc.serverTransportStream go!"mu" s)
      (srvStateLk s E) ∗
    □ (∀ (st : w32) (err : GoInterface), ⌜st ≠ W32 3 ∧ srvEndErr err⌝ -∗ E st ={⊤}=∗
        E (W32 3) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem err])))

instance srvStreamH_persistent (s : Loc) : Persistent (srvStreamH (GF := GF) s) := by
  unfold srvStreamH; infer_instance

/-- **The connection's state, under `t.mu`** (see the module docstring). -/
def srvConnLk (t : Loc) (γ : SrvConnNames) (dch : GoChan) (γd : ChanNames) : IProp GF :=
  iprop(∃ (dr cl : Bool) (sp : Loc),
    structFieldRef google_golang_org.grpc.serverTransport go!"draining" t ↦ dr ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"closed" t ↦ cl ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"stream" t ↦ sp ∗
    dghostVar γ.sp (DFrac.own (1 : Qp).half) sp ∗
    ownBroadcastChan dch γd iprop(True) (if cl then .Done else .Pending) ∗
    (⌜sp = Loc.null⌝ ∨ srvStreamH sp))

/-- **The served connection `t`** (persistent; see the module docstring). -/
def srvTransIs (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn) (γ : SrvConnNames) :
    IProp GF :=
  iprop(∃ (dch : GoChan) (γd : ChanNames),
    structFieldRef google_golang_org.grpc.serverTransport go!"conn" t ↦□ sc.conn ∗
    net.connAt sc.c sc.cn true sc.a sc.la sc.ra ∗ connIs (Gg := hG.goose_globalGS) sc.cn ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"peer" t ↦□ sc.peer ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"maxRecv" t ↦□ sc.maxRecv ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"stats" t ↦□ sc.stats ∗
    structFieldRef google_golang_org.grpc.serverTransport go!"done" t ↦□ dch ∗
    ownBroadcastChan dch γd iprop(True) .Unknown ∗
    sync.isMutex (structFieldRef google_golang_org.grpc.serverTransport go!"wmu" t)
      (srvWireLk Svc Ps sc.cn γ) ∗
    sync.isMutex (structFieldRef google_golang_org.grpc.serverTransport go!"mu" t)
      (srvConnLk t γ dch γd))

instance srvTransIs_persistent (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn)
    (γ : SrvConnNames) : Persistent (srvTransIs t Svc Ps sc γ) := by
  unfold srvTransIs; infer_instance

/-- **What `write` returns on failure**: a `connectionError`. -/
def srvWriteErr (err : GoInterface) : Prop :=
  ∃ d : GoString, err = interface.mkOk google_golang_org.grpc.connectionError.ty
    #(google_golang_org.grpc.connectionError.mk d)

end defs

end EtcdGrove
end Perennial
