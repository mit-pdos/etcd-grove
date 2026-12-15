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
  `done` channel's receive side, the two locks, and (2026-12-04, ledger) that the stats handler is `nil` or
  has `grpcStatsHandlerOk` (the server's, `srvStatsIs_ok`), which the stream's `writeHeaderLocked` and
  `WriteStatus` call.
* `srvStreamH s` (persistent): a dispatched stream's queue, its cancel function (`cancelFnOk`), its
  state lock, and the one law `closeStream` uses: from a state other than `streamDone`, an end error
  (`srvEndErr`: a `connectionError` or a `*status.Error`, never `io.EOF`) may be queued and the state
  set to `streamDone`. What the queue's items and the state mean is the stream's (stage A's
  `operateHeaders`, §1.3-§1.4 of the design).
* `srvBlockFrame kind fs f`: the frame `writeHeaderBlock` writes (the block, or its over-limit marker).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCallLib
public import Proof.google_golang_org.grpc.InvGrpcRecvQueue
public import Proof.google_golang_org.grpc.InvGrpcStats
public import Proof.google_golang_org.grpc.HeaderFields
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

/-- No frame has no fact to state. -/
theorem srvFramesOk_nil (Svc : GrpcSvc GF) (cn j : Nat) : ⊢ srvFramesOk Svc cn j [] := by
  simp only [srvFramesOk]
  itrivial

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

/-- A `*status.Error` (`status.Error`'s and `status.Errorf`'s result: not `nil`, of that pointer type,
a pointer value) is an end error. -/
theorem srvEndErr_of_statusErr (e : GoInterface) (hne : e ≠ interface.nil)
    (hty : ∀ ii, e = GoInterface.ok ii →
      ii.ty = go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty)
    (hl : ∀ ii, e = GoInterface.ok ii → ∃ l : Loc, ii.v = #l) : srvEndErr e := by
  cases e with
  | nil => exact absurd rfl hne
  | ok ii =>
    obtain ⟨l, hv⟩ := hl ii rfl
    have ht := hty ii rfl
    right
    refine ⟨l, ?_⟩
    cases ii
    simp_all [interface.mkOk]

/-- An end error is not `nil`. -/
theorem srvEndErr_ne_nil {e : GoInterface} (h : srvEndErr e) : e ≠ interface.nil := by
  rcases h with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;> (intro h; cases h)

/-- The queue item of a stream's end with the error `err` (`recvMsg{err: err}`). -/
abbrev endItem (err : GoInterface) : google_golang_org.grpc.recvMsg :=
  google_golang_org.grpc.recvMsg.mk zeroValDef slice.nil err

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
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"mu" s)
      (srvStateLk s E)) ∗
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
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransport go!"wmu" t)
      (srvWireLk Svc Ps sc.cn γ)) ∗
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransport go!"mu" t)
      (srvConnLk t γ dch γd)) ∗
    (⌜sc.stats = GoInterface.nil⌝ ∨ grpcStatsHandlerOk sc.stats))

instance srvTransIs_persistent (t : Loc) (Svc : GrpcSvc GF) (Ps : Proto GF) (sc : SrvConn)
    (γ : SrvConnNames) : Persistent (srvTransIs t Svc Ps sc γ) := by
  unfold srvTransIs; infer_instance

/-- **What `write` returns on failure**: a `connectionError`. -/
def srvWriteErr (err : GoInterface) : Prop :=
  ∃ d : GoString, err = interface.mkOk google_golang_org.grpc.connectionError.ty
    #(google_golang_org.grpc.connectionError.mk d)

/-- **The frame `writeHeaderBlock(kind, fields)` writes** for the fields `fs`: their header block
(`kind` `frameHeader`) or trailer block (`frameTrailer`) when within the client's limit, its
over-limit marker otherwise. -/
def srvBlockFrame (kind : w8) (fs : List (GoString × GoString)) (f : SrvFrame) : Prop :=
  (headerListOk fs ∧ ((kind = frameHeader ∧ f = .header fs) ∨ (kind = frameTrailer ∧ f = .trailer fs))) ∨
  (¬ headerListOk fs ∧ f = .oversized kind)

/-- The block a `writeHeaderBlock` writes is well formed and its bytes are `appendHeaderBlock`'s. -/
theorem srvBlockFrame_ok {kind : w8} {fs : List (GoString × GoString)} {f : SrvFrame}
    (hk : kind = frameHeader ∨ kind = frameTrailer) (h : srvBlockFrame kind fs f) :
    srvFrameWf f ∧ (headerListOk fs → srvFrameBytes f = headerBlock kind fs) := by
  rcases h with ⟨hok, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨hno, rfl⟩
  · exact ⟨hok, fun _ => rfl⟩
  · exact ⟨hok, fun _ => rfl⟩
  · exact ⟨hk, fun h => absurd h hno⟩

/-- **The writer's step under `t.wmu`** (`serverTransport.write`): from the lock's contents and the
caller's update for the frame `f`, the update's `Q`, the writer's token, the accessor the `Write` takes
(`write_acc` while the frames carry their facts, `write_acc_closed` once the end is closed), and the
way back to the lock invariant: after a `Write` that wrote all of `f`, or once the end is closed. -/
theorem srvWire_acc (Svc : GrpcSvc GF) (Ps : Proto GF) (cn : Nat) (γ : SrvConnNames) (W : List w8)
    (dn : Nat) (f : SrvFrame) (Q : IProp GF) (hwf : srvFrameWf f) :
    sendTok (Gg := hG.goose_globalGS) cn true Ps W ∗
      dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ∗
      ((∃ F : List SrvFrame, ⌜Ps = grpcSrvP Svc ∧ W = settingsBytes ++ (F.map srvFrameBytes).flatten ∧
          (∀ f ∈ F, srvFrameWf f) ∧ ∀ j, srvFramesPos 0 F = some j → j = dn⌝ ∗
          srvFramesOk Svc cn 0 F) ∨
        endClosedLb (Gg := hG.goose_globalGS) cn true) ∗
      (∀ (o : Option Nat) (dn : Nat), ⌜∀ j, o = some j → j = dn⌝ -∗
        dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ={⊤}=∗
          srvFrameOkOpt Svc cn o f ∗
          dghostVar γ.dn (DFrac.own (1 : Qp).half) (dn + srvDataCount f) ∗ Q) ⊢
    |={⊤}=> Q ∗ sendTok (Gg := hG.goose_globalGS) cn true Ps W ∗
      (□ (∀ (w rs : List w8), ⌜w ++ rs = srvFrameBytes f⌝ -∗
          writeP (Gg := hG.goose_globalGS) cn true Ps W w none -∗
        |={⊤,∅}=> ∃ st0 d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn true st0 ∗
          netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn true d ∗
          ∀ k res d', ⌜WriteOutcome st0 d rs k res d'⌝ -∗
            netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn true st0 -∗
            netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn true d' ={∅,⊤}=∗
              writeP (Gg := hG.goose_globalGS) cn true Ps W (w ++ rs.take k) res)) ∗
      (∀ (w : List w8) (res : Option NetErr), writeP (Gg := hG.goose_globalGS) cn true Ps W w res -∗
        ⌜res = none → w = srvFrameBytes f⌝ -∗
        ((⌜res = none⌝ -∗ srvWireLk Svc Ps cn γ) ∧
          (endClosedLb (Gg := hG.goose_globalGS) cn true -∗ srvWireLk Svc Ps cn γ))) := by
  iintro ⟨Hs, Hdn, Hw, HU⟩
  icases Hw with (⟨%F, ⟨%hPs, %hW, %hF, %hpos⟩, #HF⟩ | #Hcl)
  · imod HU $$ %(srvFramesPos 0 F) %dn %hpos Hdn with ⟨#Hf, Hdn, HQ⟩
    ihave #HF' := srvFramesOk_snoc Svc cn 0 F f $$ [HF Hf]
    · iframe HF Hf
    have hF' : ∀ g ∈ F ++ [f], srvFrameWf g := by
      intro g hg
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with h | rfl
      · exact hF g h
      · exact hwf
    have hWW : W ++ srvFrameBytes f = settingsBytes ++ ((F ++ [f]).map srvFrameBytes).flatten := by
      subst hW; simp
    ihave #HP := grpcSrvP_frames Svc cn (F ++ [f]) hF' $$ HF'
    ihave #HP' : grpcSrvP Svc cn (W ++ srvFrameBytes f) $$ [HP]
    · rw [hWW]; iexact HP
    imodintro
    iframe HQ Hs
    isplitr
    · subst hPs
      iapply write_acc (Gg := hG.goose_globalGS) cn true (grpcSrvP Svc) W (srvFrameBytes f) $$ HP'
    · iintro %w %res Hwp %hres
      isplit
      · iintro %hr
        have := hres hr
        subst this
        unfold writeP srvWireLk
        iexists W ++ srvFrameBytes f, dn + srvDataCount f
        iframe Hwp Hdn
        ileft
        iexists F ++ [f]
        iframe HF'
        ipureintro; exact ⟨hPs, hWW, hF', srvFramesPos_snoc_dn F f dn hpos⟩
      · iintro #Hc
        unfold writeP srvWireLk
        iexists W ++ w, dn + srvDataCount f
        iframe Hwp Hdn
        iright; iexact Hc
  · imod HU $$ %none %dn %(by simp) Hdn with ⟨-, Hdn, HQ⟩
    imodintro
    iframe HQ Hs
    isplitr
    · iapply write_acc_closed (Gg := hG.goose_globalGS) cn true Ps W (srvFrameBytes f) $$ Hcl
    · iintro %w %res Hwp %_
      isplit
      · iintro -
        unfold writeP srvWireLk
        iexists W ++ w, dn + srvDataCount f
        iframe Hwp Hdn
        iright; iexact Hcl
      · iintro -
        unfold writeP srvWireLk
        iexists W ++ w, dn + srvDataCount f
        iframe Hwp Hdn
        iright; iexact Hcl


/-! ## The stream's header state (`hdrMu`; #81 stage A11-A13, the design's `srvHdrLk`) -/

/-- **`s.hdrMu`'s lock invariant** (the design `S32-DESIGN.md` §1.3): `header` and `trailer` `nil` (no
`SetHeader`/`SetTrailer`/`SendHeader` with metadata is specified, so none reaches them), and whether
the header was sent (`headerSent`). -/
def srvHdrLk (s : Loc) : IProp GF :=
  iprop(∃ hs : Bool,
    structFieldRef google_golang_org.grpc.serverTransportStream go!"header" s ↦ (map.nil : GoMap) ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"trailer" s ↦ (map.nil : GoMap) ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"headerSent" s ↦ hs)

/-- **The header fields `writeHeaderLocked` writes** with no `sendCompress` and a `nil` header:
`:status: 200` and the stream's `content-type`. -/
def srvHdrFields (csub : GoString) : List google_golang_org.grpc.headerField :=
  [google_golang_org.grpc.headerField.mk go!":status" go!"200",
   google_golang_org.grpc.headerField.mk go!"content-type" (grpcHdr.contentTypeOf csub)]

/-- **The frame update a header-block writer takes** (`writeHeaderBlock`'s premise): for whichever
frame `f` it writes of the fields `hs` of the kind `kind`, at the position `o` the response counter
agrees with, the frame's fact, the counter advanced, and the caller's `Q f`. -/
def srvBlockUpd (Svc : GrpcSvc GF) (sc : SrvConn) (γ : SrvConnNames) (kind : w8)
    (hs : List google_golang_org.grpc.headerField) (Q : SrvFrame → IProp GF) : IProp GF :=
  iprop(∀ (f : SrvFrame), ⌜srvBlockFrame kind (hfPairs hs) f⌝ -∗
    ∀ (o : Option Nat) (dn : Nat), ⌜∀ j, o = some j → j = dn⌝ -∗
    dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ={⊤}=∗
      srvFrameOkOpt Svc sc.cn o f ∗
      dghostVar γ.dn (DFrac.own (1 : Qp).half) (dn + srvDataCount f) ∗ Q f)

/-- **The frame update a writer takes for the one frame `f`** (`write`'s premise): at the position `o`
the response counter agrees with, the frame's fact, the counter advanced, and the caller's `Q`. -/
def srvFrameUpd (Svc : GrpcSvc GF) (sc : SrvConn) (γ : SrvConnNames) (f : SrvFrame) (Q : IProp GF) :
    IProp GF :=
  iprop(∀ (o : Option Nat) (dn : Nat), ⌜∀ j, o = some j → j = dn⌝ -∗
    dghostVar γ.dn (DFrac.own (1 : Qp).half) dn ={⊤}=∗
      srvFrameOkOpt Svc sc.cn o f ∗
      dghostVar γ.dn (DFrac.own (1 : Qp).half) (dn + srvDataCount f) ∗ Q)


/-! ## `WriteStatus`'s trailer (#81 stage A12) -/

/-- **The status `st` carries no details** (persistent): its `*spb.Status` (`st.s`, non-nil, read-only)
has an empty `Details` list. `WriteStatus` then sends no `grpc-status-details-bin` (its branch marshals the
status with protobuf-go, which has no spec here); the statuses a handler returns through etcd's
`v3rpc` (`status.Error`/`New`) have none. -/
def srvStatusNoDetails (st : Loc) : IProp GF :=
  iprop(∃ (p : Loc) (d : GoSlice),
    st.[google_golang_org.grpc.internal.status.Status, go!"s"] ↦□ p ∗ ⌜p ≠ null⌝ ∗
    p.[google_golang_org.genproto.googleapis.rpc.status.Status, go!"Details"] ↦□ d ∗
    d ↦*□ ([] : List Loc))

instance srvStatusNoDetails_persistent (st : Loc) : Persistent (srvStatusNoDetails (GF := GF) st) := by
  unfold srvStatusNoDetails; infer_instance

/-- `grpc-status`'s value of the code `c`: `strconv.Itoa(int(c))`. -/
def srvCodeStr (c : w32) : GoString :=
  _root_.Perennial.internal.strconv.fmtInt (W64 (uint.Z c)) (W64 10)

/-- **The trailer fields `WriteStatus` writes** for the code `c` and message `m`: after `:status: 200` and
the stream's `content-type` when the header was not sent (a trailers-only response, `first`),
`grpc-status` and `grpc-message` (`encodeGrpcMessage`). -/
def srvTrailerFields (first : Bool) (csub : GoString) (c : w32) (m : GoString) :
    List google_golang_org.grpc.headerField :=
  (if first then srvHdrFields csub else []) ++
  [google_golang_org.grpc.headerField.mk go!"grpc-status" (srvCodeStr c),
   google_golang_org.grpc.headerField.mk go!"grpc-message" (grpcHdr.grpcMsgEnc m)]

end defs

end EtcdGrove
end Perennial
