/-
**One client stream's connection** (#81 group C, step 1: the design `c2/DESIGN.md` of the grpc
track, zeldovich-proving-3): the vocabulary of the specs of the grpc model's `clientTransportStream`
(`models/grpc/model_transport.go`), the client side of `InvGrpcSrvConn.lean`. Internal to grpc (not
in `etc/api/grpc.txt`); definitions only, no axiom.

So far the state under `s.mu`, which every accessor reads:

* `CliSt`: the fields `s.mu` guards that the stream's methods read under it (`state`,
  `headerChanClosed`, `headerValid`, `noHeaders`, `header`, `trailer`, `status`, `bytesReceived`,
  `unprocessed`), as one record. `recvCompress` is not among them: it is read with no lock once the
  header channel is closed (`RecvCompress`), so what holds it is the meaning's (the design's C-F7).
* `cliStateLk s E` (`s.mu`'s lock invariant): those fields at some `σ`, and their meaning `E σ`, the
  stream's (the header and end protocol of the design, §1.2: set by the reader and by whoever wins
  `closeStream`). It is a parameter here, so that the accessors' specs hold of every meaning: each
  takes the caller's update on `E` at the state it reads.

And, for the `ClientConn` methods the transport calls (`addStream`, `removeStream`), `cc.mu`'s
writer's exchange of `sc` for the write side (`cliConnMu_take`, `cliConnMu_give`: the same lemmas as
`ClientConn__exitIdleMode.lean`'s `connMu_take`/`connMu_give`, which a proof module cannot share).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.InvDial
public import Proof.google_golang_org.grpc.internal.status.Methods
import all Proof.google_golang_org.grpc.InvGrpcCallLib

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

/-- **The state `s.mu` guards** (see the module docstring). -/
structure CliSt [GooseExts] where
  state : w32
  hcc : Bool
  hv : Bool
  nh : Bool
  hdr : GoMap
  trl : GoMap
  st : Loc
  br : Bool
  unp : Bool

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`s.mu`'s lock invariant**: the fields at `σ`, and their meaning `E σ`. -/
def cliStateLk (s : Loc) (E : CliSt → IProp GF) : IProp GF :=
  iprop(∃ σ : CliSt,
    structFieldRef google_golang_org.grpc.clientTransportStream go!"state" s ↦ σ.state ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"headerChanClosed" s ↦ σ.hcc ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"headerValid" s ↦ σ.hv ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"noHeaders" s ↦ σ.nh ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"header" s ↦ σ.hdr ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"trailer" s ↦ σ.trl ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"status" s ↦ σ.st ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"bytesReceived" s ↦ σ.br ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"unprocessed" s ↦ σ.unp ∗
    E σ)

/-- **`s.mu`**: the client stream `s`'s state lock, its state meaning `E` (persistent). -/
def cliStateMu (s : Loc) (E : CliSt → IProp GF) : IProp GF :=
  (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.clientTransportStream go!"mu" s)
    (cliStateLk s E))

instance cliStateMu_persistent (s : Loc) (E : CliSt → IProp GF) :
    Persistent (cliStateMu s E) := by
  unfold cliStateMu; infer_instance

open google_golang_org.grpc (ClientConn) in
/-- Two whole points-tos of one pointer cell exclude each other. -/
theorem cl_loc_pointsto_excl (l : Loc) (v1 v2 : Loc) :
    (l ↦ v1 : IProp GF) ∗ l ↦ v2 ⊢ False := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %He
  subst He
  ihave H := (typedPointsto_frac_add (GF := GF) l v1 1 1).2 $$ [H1 H2]
  · iframe
  ihave H := typedPointsto_split l v1 _ $$ H
  have hh : (typedPointstoDef (GF := GF) l v1 (DFrac.own (1 + 1)) : IProp GF) ⊢
      heapPointsto l (DFrac.own (1 + 1)) #v1 := .rfl
  ihave H := hh $$ H
  ihave %Hv := heapPointsto_frac_valid l (1 + 1) #v1 $$ H
  exfalso
  rw [Qp.val_add] at Hv
  have h1 : (1 : Qp).val = 1 := rfl
  rw [h1] at Hv
  grind

open google_golang_org.grpc (ClientConn) in
/-- `cc.mu`'s writer exchanges the whole of `sc` for the write side (`connMuInv`'s invariant). -/
theorem cliConnMu_take (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ={⊤}=∗ ▷ connMuW conn γ addrs := by
  iintro #Hinv Hsc
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc2 | Hw)
  · iexfalso
    iapply cl_loc_pointsto_excl $$ [Hsc Hsc2]
    iframe
  imod Hclose $$ [Hsc] with -
  · inext; ileft; iexact Hsc
  imodintro
  iexact Hw

open google_golang_org.grpc (ClientConn) in
/-- `cc.mu`'s writer gives the write side back for the whole of `sc`. -/
theorem cliConnMu_give (γ : GrpcConnNames) (conn : Loc) (addrs : List GoString) :
    ⊢ inv (grpcConnMuN γ) iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨
        connMuW (GF := GF) conn γ addrs) -∗
      ▷ connMuW conn γ addrs ={⊤}=∗ structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null := by
  iintro #Hinv Hw
  imod inv_acc (E := ⊤) (show ↑(grpcConnMuN γ) ⊆ (⊤ : CoPset) from CoPset.subseteq_top) $$ Hinv
    with ⟨Hi, Hclose⟩
  icases Hi with (>Hsc | Hw2)
  · imod Hclose $$ [Hw] with -
    · inext; iright; iexact Hw
    imodintro
    iexact Hsc
  · iunfold connMuW at Hw Hw2
    icases Hw with ⟨%rw1, %i1, %n1, >Hrw1, -⟩
    icases Hw2 with ⟨%rw2, %i2, %n2, >Hrw2, -⟩
    iexfalso
    iapply cl_loc_pointsto_excl $$ [Hrw1 Hrw2]
    iframe

end defs


/-! ## The wire, the channels and the stream's handle (rows 10-12 of the design)

* `cliSent Svc cn fs κ ent W up cw` (persistent): the client wrote, on `cn`, its preface, the head
  `fs` (which opened the call `κ` of the entry `ent`: `callHeadIs`), `up` data frames, each a request
  of the up queue at its position, and the close frame exactly when `cw`, whose up queue is then
  closed after as many requests.
* `cliWireLk Svc Pc cn fs κ ent γ` (`s.wmu`'s lock invariant, after the design's C-E2): the dialer's
  `sendTok` at the bytes written `W`, the wire lock's halves of the send counters `γ.up` (data frames)
  and `γ.cw` (close frame written), and one of three arms: the bare preface before the head (with
  `γ.hd`, whole, at `false`); the head and frames with their facts (`γ.hd` persistent at `true`); or
  the end closed (`endClosedLb`), after which a `Write` writes nothing.
* `cliChans s cs γ σ` (in `s.mu`'s meaning): the header channel, `Pending` with `recvCompress`
  owned while `headerChanClosed` is false, `Done` after (its payload: `recvCompress` frozen,
  the design's C-F7); the `done` channel, `Pending` with `γ.en` whole at `false` while the state is
  not `streamDone`, `Done` with `γ.en` persistent at `true` after.
* `cliStreamH s cs Svc Pc fs κ ent γ E I` (persistent): the stream's read-only fields, its
  connection, the `ClientConn`'s core (for `removeStream`), its queue (items' meaning `I`), its
  channels, and its two locks (`s.mu`'s meaning `cliChans ∗ E`).
* `cliRstOk γ`: the witness `closeStream(…, rst = true)` takes (the design's G1): the head was
  written, or the stream has ended (then `closeStream` returns before writing).
-/

/-- **A client stream's ghost names** (see above). -/
structure CliConnNames where
  up : GName
  cw : GName
  hd : GName
  en : GName
  hch : ChanNames
  dch : ChanNames

/-- **A client stream's read-only facts**: the `ClientConn` `cc`; the connection `cn`, whose dialer's
end (`false`) is the `*TCPConn` `c`, dialed to `a`, with the addresses `la`, `ra`; the attempt's
context `ctx`, the method, the receive limit; the queue `q`; the header and `done` channels. -/
structure CliStream [GooseExts] where
  cc : Loc
  cn : Nat
  c : Loc
  a : GoString
  la : GoInterface
  ra : GoInterface
  ctx : GoInterface
  method : GoString
  maxRecv : w64
  q : Loc
  hch : GoChan
  dch : GoChan

section wire
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [HasExt netExt] [π : NetProtoGS] [σs : NetSlotGS]

/-- The `net.Conn` a client stream holds: its `*TCPConn`. -/
abbrev CliStream.conn (cs : CliStream) : GoInterface :=
  interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #cs.c

/-- **What the client wrote after its preface** (see the section's docstring). -/
def cliSent (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (cw : Bool) : IProp GF :=
  iprop(□ ∃ (ds : List (List w8)) (c : List w8),
    ⌜W = clientPrefaceBytes ++ headFrame fs ++ (ds.map dataFrame).flatten ++ c ∧ headOk fs ∧
      headKeysLower fs ∧ (∀ bs ∈ ds, bs.length < 2 ^ 32) ∧ ds.length = up ∧
      ((c = [] ∧ cw = false) ∨ (c = closeFrame ∧ cw = true))⌝ ∗
    callHeadIs Svc cn fs κ ent ∗
    □ ([∗list] i ↦ bs ∈ ds, ∃ m : ent.wq.M, upAt (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s i m ∗
        ⌜protoEncodes ent.wq.ty (ent.wq.tree m) bs⌝) ∗
    (⌜c = []⌝ ∨ ⌜c = closeFrame⌝ ∗ ∃ L : List ent.wq.M,
      upClosed (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ∗
      upLb (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ∗ ⌜L.length = ds.length⌝))

instance cliSent_persistent Svc cn fs κ ent W up cw :
    Persistent (cliSent (GF := GF) Svc cn fs κ ent W up cw) := by
  unfold cliSent; infer_instance

/-- **The wire, under `s.wmu`** (see the section's docstring). -/
def cliWireLk (Svc : GrpcSvc GF) (Pc : Proto GF) (cn : Nat) (fs : List (GoString × GoString))
    (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames) : IProp GF :=
  iprop(∃ (W : List w8) (up : Nat) (cw : Bool),
    sendTok (Gg := hG.goose_globalGS) cn false Pc W ∗
    dghostVar γ.up (DFrac.own (1 : Qp).half) up ∗ dghostVar γ.cw (DFrac.own (1 : Qp).half) cw ∗
    ((⌜W = clientPrefaceBytes⌝ ∗ dghostVar γ.hd (DFrac.own 1) false) ∨
     (⌜Pc = grpcCliP Svc⌝ ∗ dghostVar γ.hd DFrac.discard true ∗ cliSent Svc cn fs κ ent W up cw) ∨
     endClosedLb (Gg := hG.goose_globalGS) cn false))

/-- The frames' protocol fact, with a cancel or not at the end. -/
theorem cliSent_P (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (cw : Bool) (x : List w8)
    (hx : x = [] ∨ x = cancelFrame) :
    cliSent Svc cn fs κ ent W up cw ⊢ grpcCliP Svc cn (W ++ x) := by
  unfold cliSent grpcCliP cliFramesOk
  iintro #⟨%ds, %c, ⟨%hW, %hok, %hlow, %hds, %hup, %hc⟩, #Hh, #Hds, #Hc⟩
  iright
  iexists fs, κ, ent, (ds.map dataFrame).flatten ++ c ++ x
  isplitr
  · ipureintro
    refine ⟨?_, hok, hlow⟩
    subst hW; simp
  iframe Hh
  imodintro
  iexists ds, c, x
  isplitr
  · ipureintro; exact ⟨List.prefix_refl _, hds, hx⟩
  iframe Hds
  icases Hc with (%h | ⟨%h, %L, #H1, #H2, %h3⟩)
  · ileft; ipureintro; exact h
  · iright
    isplitr
    · ipureintro; exact h
    iexists L
    iframe H1 H2
    ipureintro; exact h3

/-- One more data frame, a request of the up queue at the position `up`. -/
theorem cliSent_data (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (bs : List w8) (m : ent.wq.M)
    (hbs : bs.length < 2 ^ 32) (henc : protoEncodes ent.wq.ty (ent.wq.tree m) bs) :
    cliSent Svc cn fs κ ent W up false ∗
      upAt (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s up m ⊢
      cliSent Svc cn fs κ ent (W ++ dataFrame bs) (up + 1) false := by
  unfold cliSent
  iintro ⟨#⟨%ds, %c, ⟨%hW, %hok, %hlow, %hds, %hup, %hc⟩, #Hh, #Hds, #Hc⟩, #Hm⟩
  have hc0 : c = [] := by
    rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · cases h
  imodintro
  iexists ds ++ [bs], []
  isplitr
  · ipureintro
    refine ⟨?_, hok, hlow, ?_, ?_, .inl ⟨rfl, rfl⟩⟩
    · subst hW hc0; simp
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with h | rfl
      · exact hds b h
      · exact hbs
    · simp [hup]
  iframe Hh
  isplitl
  · imodintro
    iapply BigSepL.bigSepL_snoc.2
    iframe Hds
    iexists m
    rw [hup]
    iframe Hm
    ipureintro; exact henc
  · ileft; ipureintro; rfl

/-- The close frame, the up queue closed after the `up` requests sent. -/
theorem cliSent_close (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (L : List ent.wq.M) (hL : L.length = up) :
    cliSent Svc cn fs κ ent W up false ∗
      upClosed (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ∗
      upLb (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ⊢
      cliSent Svc cn fs κ ent (W ++ closeFrame) up true := by
  unfold cliSent
  iintro ⟨#⟨%ds, %c, ⟨%hW, %hok, %hlow, %hds, %hup, %hc⟩, #Hh, #Hds, #Hc⟩, #H1, #H2⟩
  have hc0 : c = [] := by
    rcases hc with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · cases h
  imodintro
  iexists ds, closeFrame
  isplitr
  · ipureintro
    refine ⟨?_, hok, hlow, hds, hup, .inr ⟨rfl, rfl⟩⟩
    subst hW hc0; simp
  iframe Hh Hds
  iright
  isplitr
  · ipureintro; rfl
  iexists L
  iframe H1 H2
  ipureintro; omega

/-- The header channel's payload: `recvCompress`, frozen at the channel's close (the design's C-F7). -/
def cliHdrP (s : Loc) : IProp GF :=
  iprop(∃ v : GoString,
    structFieldRef google_golang_org.grpc.clientTransportStream go!"recvCompress" s ↦□ v)

instance cliHdrP_persistent (s : Loc) : Persistent (cliHdrP (GF := GF) s) := by
  unfold cliHdrP; infer_instance

/-- **The channels, in `s.mu`'s meaning** (see the section's docstring). -/
def cliChans (s : Loc) (cs : CliStream) (γ : CliConnNames) (σ : CliSt) : IProp GF :=
  iprop((if σ.hcc then ownBroadcastChan cs.hch γ.hch (cliHdrP s) .Done
         else (∃ v : GoString,
            structFieldRef google_golang_org.grpc.clientTransportStream go!"recvCompress" s ↦ v) ∗
          ownBroadcastChan cs.hch γ.hch (cliHdrP s) .Pending) ∗
    (if σ.state = W32 3 then ownBroadcastChan cs.dch γ.dch iprop(True) .Done ∗
        dghostVar γ.en DFrac.discard true
     else ownBroadcastChan cs.dch γ.dch iprop(True) .Pending ∗ dghostVar γ.en (DFrac.own 1) false))

/-- **A client stream's persistent handle** (see the section's docstring). -/
def cliStreamH (s : Loc) (cs : CliStream) (Svc : GrpcSvc GF) (Pc : Proto GF)
    (fs : List (GoString × GoString)) (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames)
    (E : CliSt → IProp GF) (I : List google_golang_org.grpc.recvMsg → IProp GF) : IProp GF :=
  iprop(∃ (γc : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
      (Ok : IProp GF → Prop),
    structFieldRef google_golang_org.grpc.clientTransportStream go!"cc" s ↦□ cs.cc ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"conn" s ↦□ cs.conn ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"ctx" s ↦□ cs.ctx ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"method" s ↦□ cs.method ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"maxRecv" s ↦□ cs.maxRecv ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"recv" s ↦□ cs.q ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"headerChan" s ↦□ cs.hch ∗
    structFieldRef google_golang_org.grpc.clientTransportStream go!"done" s ↦□ cs.dch ∗
    net.connAt cs.c cs.cn false cs.a cs.la cs.ra ∗ connIs (Gg := hG.goose_globalGS) cs.cn ∗
    isRecvQueue cs.q I ∗ grpcConnCore cs.cc γc addrs ics dopts Ok ∗
    ownBroadcastChan cs.hch γ.hch (cliHdrP s) .Unknown ∗
    ownBroadcastChan cs.dch γ.dch iprop(True) .Unknown ∗
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.clientTransportStream go!"wmu" s)
      (cliWireLk Svc Pc cs.cn fs κ ent γ)) ∗
    cliStateMu s (fun σ => iprop(cliChans s cs γ σ ∗ E σ)))

instance cliStreamH_persistent s cs Svc Pc fs κ ent γ E I :
    Persistent (cliStreamH (GF := GF) s cs Svc Pc fs κ ent γ E I) := by
  unfold cliStreamH; infer_instance

/-- **`closeStream(…, rst = true)`'s witness** (the design's G1): the head was written, or the
stream has ended. -/
def cliRstOk (γ : CliConnNames) : IProp GF :=
  iprop(dghostVar γ.hd DFrac.discard true ∨ dghostVar γ.en DFrac.discard true)

instance cliRstOk_persistent γ : Persistent (cliRstOk (GF := GF) γ) := by
  unfold cliRstOk; infer_instance

/-- **The trailer metadata `closeStream` is given**: `nil` (no rows), or a map the caller owns. -/
def cliMdOk (md : GoMap) (M : GMap GoString GoSlice) : IProp GF :=
  iprop(⌜md = map.nil ∧ GMap.size M = 0⌝ ∨ ∃ dq : DFrac, md ↦${dq} M)

/-- `len(mdata)` of `closeStream`'s metadata, and the model's bound on its size. -/
theorem wp_cliMd_len (md : GoMap) (M : GMap GoString GoSlice) :
    {{ cliMdOk (GF := GF) md M }}
      (App (Val #(functions go.len [go.GoType.MapType go.string (go.GoType.SliceType go.string)]))
        (Val #md))
    {{ RET #(W64 (GMap.size M)); cliMdOk md M ∗ ⌜GMap.size M < 2 ^ 63⌝ }} := by
  iintro %Φ Hmd HΦ
  iunfold cliMdOk at Hmd
  icases Hmd with (⟨%hnil, %hsz⟩ | ⟨%dq, Hm⟩)
  · subst hnil
    rw [hsz]
    wp_auto
    iapply HΦ
    isplitl
    · unfold cliMdOk; ileft; ipureintro; exact ⟨rfl, hsz⟩
    · ipureintro; omega
  · iapply (wp_map_len_lt (t := go.GoType.MapType go.string (go.GoType.SliceType go.string)) md M dq) $$ Hm
    inext
    iintro ⟨Hm, %h⟩
    iapply HΦ
    isplitl
    · unfold cliMdOk; iright; iexists dq; iexact Hm
    · ipureintro; exact h

/-- While the stream is not done (`γ.en` whole at `false`), `cliRstOk` is the head's witness. -/
theorem cliRstOk_live (γ : CliConnNames) (rst : Bool) :
    dghostVar (GF := GF) γ.en (DFrac.own 1) false ∗ (⌜rst = false⌝ ∨ cliRstOk γ) ⊢
      dghostVar γ.en (DFrac.own 1) false ∗ (⌜rst = false⌝ ∨ dghostVar γ.hd DFrac.discard true) := by
  iintro ⟨Hen, Hr⟩
  icases Hr with (%h | Hr)
  · iframe Hen; ileft; ipureintro; exact h
  · iunfold cliRstOk at Hr
    icases Hr with (Hhd | Hen2)
    · iframe Hen; iright; iexact Hhd
    · icombine Hen Hen2 gives %h
      obtain ⟨-, h⟩ := h
      cases h

/-- **The cancel frame's accessor under `s.wmu`** (`closeStream(…, rst = true)`): with the head
written (`γ.hd` at `true`), the lock's arm is the head's, whose protocol takes a cancel at the end
(`cliSent_P`), or the closed end's, where nothing is written (`write_acc_closed`). -/
theorem cliWire_cancel_acc (Svc : GrpcSvc GF) (Pc : Proto GF) (cn : Nat)
    (fs : List (GoString × GoString)) (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames)
    (W : List w8) (up : Nat) (cw : Bool) :
    dghostVar γ.hd DFrac.discard true ∗
      ((⌜W = clientPrefaceBytes⌝ ∗ dghostVar γ.hd (DFrac.own 1) false) ∨
       (⌜Pc = grpcCliP Svc⌝ ∗ dghostVar γ.hd DFrac.discard true ∗ cliSent Svc cn fs κ ent W up cw) ∨
       endClosedLb (Gg := hG.goose_globalGS) cn false) ⊢
      □ (∀ (w rs : List w8), ⌜w ++ rs = cancelFrame⌝ -∗
          writeP (Gg := hG.goose_globalGS) cn false Pc W w none -∗
        |={⊤,∅}=> ∃ st0 d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn false st0 ∗
          netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn false d ∗
          ∀ k res d', ⌜WriteOutcome st0 d rs k res d'⌝ -∗
            netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn false st0 -∗
            netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn false d' ={∅,⊤}=∗
              writeP (Gg := hG.goose_globalGS) cn false Pc W (w ++ rs.take k) res) := by
  iintro ⟨#Hhd, Harm⟩
  icases Harm with (⟨-, Hpre⟩ | ⟨%hP, -, #Hs⟩ | #Hcl)
  · icombine Hhd Hpre gives %h
    obtain ⟨-, h⟩ := h
    cases h
  · subst hP
    ihave #HP := cliSent_P Svc cn fs κ ent W up cw cancelFrame (.inr rfl) $$ Hs
    iapply write_acc (Gg := hG.goose_globalGS) cn false (grpcCliP Svc) W cancelFrame $$ HP
  · iapply write_acc_closed (Gg := hG.goose_globalGS) cn false Pc W cancelFrame $$ Hcl

/-- **A status of code `c` and message `m`, as `status.Convert` returns it** (persistent): its
`Code()` and `Message()`. -/
def convStatusIs (st : Loc) (c : w32) (m : GoString) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, ▷ Φ #c -∗
      WP (App (Val (st @!! go.GoType.PointerType google_golang_org.grpc.status.Status.ty @!! go!"Code"))
        (Val #())) {{ Φ }}) ∗
    □ (∀ Φ : val → IProp GF, ▷ Φ #m -∗
      WP (App (Val (st @!! go.GoType.PointerType google_golang_org.grpc.status.Status.ty @!! go!"Message"))
        (Val #())) {{ Φ }}))

instance convStatusIs_persistent st c m : Persistent (convStatusIs (GF := GF) st c m) := by
  unfold convStatusIs; infer_instance

/-- The nil metadata (`closeStream(…, nil)`): no rows. -/
theorem cliMdOk_nil : ⊢ cliMdOk (GF := GF) map.nil (∅ : GMap GoString GoSlice) := by
  unfold cliMdOk
  ileft
  ipureintro
  exact ⟨rfl, GMap.map_size_empty⟩

omit [HasExt netExt] π σs in
/-- **`st.Err()` of a read-only status of a code other than `OK`** (`internal/status/status.go:125`:
`&Error{s: s}`): a fresh `*status.Error` holding it (`status.grpcStatusIs`). What `closeStream`'s
callers pass after `transportFailure`, `status.New`, `status.Newf`. -/
theorem status.Status.Err.wp_proofRo [google_golang_org.grpc.internal.status.Assumptions]
    (st : Loc) (c : w32) (m : GoString) (hc : c ≠ W32 0) :
    {{ status.statusAt (GF := GF) st c m }}
      (App (Val (st @!! go.GoType.PointerType google_golang_org.grpc.internal.status.Status.ty @!!
        go!"Err")) (Val #()))
    {{ (e : GoInterface), RET #e; ∃ ei : GoInterfaceOk, ⌜e = GoInterface.ok ei⌝ ∗
        status.grpcStatusIs ei st c m }} := by
  wp_start as #Hs
  (try wp_auto)
  wp_apply Status.Code.wp_proofRo st c m $$ Hs
  (try wp_auto)
  rw [decide_eq_false hc]
  (try wp_auto)
  wp_alloc l as Hl
  iStructNamed Hl
  ipersist s
  (try wp_auto)
  iapply HΦ
  iexists ⟨go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty, #l⟩
  isplitr
  · ipureintro; rfl
  unfold status.grpcStatusIs
  isplitr
  · ipureintro; rfl
  iexists l
  iframe s Hs
  ipureintro; rfl

/-- **The bytes `Write` writes**: the data frame of the message, if any, then the close frame if `last`. -/
def cliWriteBytes (o : Option (List w8)) (last : Bool) : List w8 :=
  (match o with | some bs => dataFrame bs | none => []) ++ (if last then closeFrame else [])

/-- The data frames `Write` writes: one per message. -/
def cliWriteCount (o : Option (List w8)) : Nat :=
  match o with | some _ => 1 | none => 0

/-- **The facts of what `Write` writes** (persistent): the message's request at the position `up`, and,
with `last`, the up queue closed after the requests sent. -/
def cliWriteFacts (κ : CallNames) (ent : GrpcSvcEntry GF) (up : Nat)
    (o : Option (List w8 × ent.wq.M)) (last : Bool) (L : List ent.wq.M) : IProp GF :=
  iprop((match o with
      | some (bs, m) => ⌜bs.length < 2 ^ 32 ∧ protoEncodes ent.wq.ty (ent.wq.tree m) bs⌝ ∗
          upAt (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s up m
      | none => True) ∗
    (if last then upClosed (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ∗
        upLb (Req := ProtoWire.msg (GF := GF) ent.wq) κ.s L ∗
        ⌜L.length = up + cliWriteCount (o.map Prod.fst)⌝
     else True))

instance cliWriteFacts_persistent κ ent up o last L :
    Persistent (cliWriteFacts (GF := GF) κ ent up o last L) := by
  unfold cliWriteFacts
  cases o with
  | none => cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  | some p => cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- What the client wrote, after a `Write`'s bytes with their facts. -/
theorem cliSent_write (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (o : Option (List w8 × ent.wq.M)) (last : Bool)
    (L : List ent.wq.M) :
    cliSent Svc cn fs κ ent W up false ∗ cliWriteFacts κ ent up o last L ⊢
      cliSent Svc cn fs κ ent (W ++ cliWriteBytes (o.map Prod.fst) last)
        (up + cliWriteCount (o.map Prod.fst)) last := by
  unfold cliWriteFacts
  iintro ⟨#Hs, Ho, Hl⟩
  -- the data frame
  ihave #Hs1 : cliSent Svc cn fs κ ent (W ++ (match o.map Prod.fst with | some bs => dataFrame bs | none => []))
      (up + cliWriteCount (o.map Prod.fst)) false $$ [Ho]
  · cases o with
    | none => simp only [Option.map_none, cliWriteCount, List.append_nil, Nat.add_zero]; iexact Hs
    | some p =>
      obtain ⟨bs, m⟩ := p
      icases Ho with ⟨%h, #Hm⟩
      simp only [Option.map_some, cliWriteCount]
      iapply cliSent_data Svc cn fs κ ent W up bs m h.1 h.2
      iframe Hs Hm
  cases last with
  | false =>
    simp only [cliWriteBytes, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    iexact Hs1
  | true =>
    simp only [cliWriteBytes, ↓reduceIte]
    icases Hl with ⟨#H1, #H2, %hL⟩
    rw [← List.append_assoc]
    iapply cliSent_close Svc cn fs κ ent _ _ L hL
    iframe Hs1 H1 H2

/-- `cliSent_P` with nothing after. -/
theorem cliSent_P0 (Svc : GrpcSvc GF) (cn : Nat) (fs : List (GoString × GoString)) (κ : CallNames)
    (ent : GrpcSvcEntry GF) (W : List w8) (up : Nat) (cw : Bool) :
    cliSent Svc cn fs κ ent W up cw ⊢ grpcCliP Svc cn W := by
  iintro #H
  ihave #HP := cliSent_P Svc cn fs κ ent W up cw [] (.inl rfl) $$ H
  rw [List.append_nil]
  iexact HP

/-- **`Write`'s step under `s.wmu`**: from the lock's contents (the head written, `γ.hd` at `true`), the
send side's halves (`γ.up` at `up`, `γ.cw` at `false`) and the facts of what it writes: both halves
moved on, the accessor the `Write` takes (`write_acc` in the head's arm, `write_acc_closed` at a closed
end), and the way back to the lock invariant, after a `Write` that wrote it all or once the end is
closed. -/
theorem cliWire_write_acc (Svc : GrpcSvc GF) (Pc : Proto GF) (cn : Nat)
    (fs : List (GoString × GoString)) (κ : CallNames) (ent : GrpcSvcEntry GF) (γ : CliConnNames)
    (W : List w8) (upL : Nat) (cwL : Bool) (up : Nat) (o : Option (List w8 × ent.wq.M)) (last : Bool)
    (L : List ent.wq.M) :
    dghostVar γ.hd DFrac.discard true ∗ cliWriteFacts κ ent up o last L ∗
      dghostVar γ.up (DFrac.own (1 : Qp).half) upL ∗ dghostVar γ.cw (DFrac.own (1 : Qp).half) cwL ∗
      dghostVar γ.up (DFrac.own (1 : Qp).half) up ∗ dghostVar γ.cw (DFrac.own (1 : Qp).half) false ∗
      ((⌜W = clientPrefaceBytes⌝ ∗ dghostVar γ.hd (DFrac.own 1) false) ∨
       (⌜Pc = grpcCliP Svc⌝ ∗ dghostVar γ.hd DFrac.discard true ∗ cliSent Svc cn fs κ ent W upL cwL) ∨
       endClosedLb (Gg := hG.goose_globalGS) cn false) ⊢
    |={⊤}=> dghostVar γ.up (DFrac.own (1 : Qp).half) (up + cliWriteCount (o.map Prod.fst)) ∗
      dghostVar γ.cw (DFrac.own (1 : Qp).half) last ∗
      (□ (∀ (w rs : List w8), ⌜w ++ rs = cliWriteBytes (o.map Prod.fst) last⌝ -∗
          writeP (Gg := hG.goose_globalGS) cn false Pc W w none -∗
        |={⊤,∅}=> ∃ st0 d, netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn false st0 ∗
          netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn false d ∗
          ∀ k res d', ⌜WriteOutcome st0 d rs k res d'⌝ -∗
            netEnd (extGlobalGS netExt (G := hG.goose_globalGS)) cn false st0 -∗
            netDir (extGlobalGS netExt (G := hG.goose_globalGS)) cn false d' ={∅,⊤}=∗
              writeP (Gg := hG.goose_globalGS) cn false Pc W (w ++ rs.take k) res)) ∗
      (∀ (w : List w8) (res : Option NetErr), writeP (Gg := hG.goose_globalGS) cn false Pc W w res -∗
        ⌜res = none → w = cliWriteBytes (o.map Prod.fst) last⌝ -∗
        ((⌜res = none⌝ -∗ cliWireLk Svc Pc cn fs κ ent γ) ∧
          (endClosedLb (Gg := hG.goose_globalGS) cn false -∗ cliWireLk Svc Pc cn fs κ ent γ))) := by
  iintro ⟨#Hhd, #HF, HuL, HcL, Hu, Hc, Harm⟩
  icombine HuL Hu gives %hu
  obtain ⟨-, hu⟩ := hu
  icombine HcL Hc gives %hc
  obtain ⟨-, hc⟩ := hc
  subst hu hc
  ihave Hu2 := dghostVar_update_halves (upL + cliWriteCount (o.map Prod.fst)) γ.up upL upL $$ HuL Hu
  imod Hu2 with ⟨HuL, Hu⟩
  ihave Hc2 := dghostVar_update_halves last γ.cw false false $$ HcL Hc
  imod Hc2 with ⟨HcL, Hc⟩
  imodintro
  iframe Hu Hc
  icases Harm with (⟨-, Hpre⟩ | ⟨%hP, -, #Hs⟩ | #Hcl)
  · icombine Hhd Hpre gives %h
    obtain ⟨-, h⟩ := h
    cases h
  · subst hP
    ihave #Hs' := cliSent_write Svc cn fs κ ent W upL o last L $$ [Hs HF]
    · iframe Hs HF
    ihave #HP := cliSent_P0 Svc cn fs κ ent _ _ _ $$ Hs'
    isplitr
    · iapply write_acc (Gg := hG.goose_globalGS) cn false (grpcCliP Svc) W _ $$ HP
    · iintro %w %res Hwp %hres
      isplit
      · iintro %hr
        have := hres hr
        subst this
        unfold writeP cliWireLk
        iexists W ++ cliWriteBytes (o.map Prod.fst) last, upL + cliWriteCount (o.map Prod.fst), last
        iframe Hwp HuL HcL
        iright; ileft
        isplitr
        · ipureintro; rfl
        iframe Hhd Hs'
      · iintro #Hc
        unfold writeP cliWireLk
        iexists W ++ w, upL + cliWriteCount (o.map Prod.fst), last
        iframe Hwp HuL HcL
        iright; iright; iexact Hc
  · isplitr
    · iapply write_acc_closed (Gg := hG.goose_globalGS) cn false Pc W _ $$ Hcl
    · iintro %w %res Hwp %_
      isplit
      · iintro -
        unfold writeP cliWireLk
        iexists W ++ w, upL + cliWriteCount (o.map Prod.fst), last
        iframe Hwp HuL HcL
        iright; iright; iexact Hcl
      · iintro -
        unfold writeP cliWireLk
        iexists W ++ w, upL + cliWriteCount (o.map Prod.fst), last
        iframe Hwp HuL HcL
        iright; iright; iexact Hcl

/-- A slice's contents, restated (`Write`'s bytes as `cliWriteBytes`). -/
theorem cl_ownSlice_restate (sl : GoSlice) (l1 l2 : List w8) :
    (sl ↦* l1 : IProp GF) ⊢ ⌜l1 = l2⌝ -∗ sl ↦* l2 := by
  iintro H %h
  subst h
  iexact H

/-- **The stream's context** (persistent; for `waitOnHeader`, `ReadMessageHeader`, `handleRSTStream`):
the handle's `ctx` is `ci`, a context of description `cd` (`context.isContext`). -/
def cliCtxOk (cs : CliStream) (ci : GoInterfaceOk) (cd : _root_.Perennial.context.ContextDesc (IProp GF)) :
    IProp GF :=
  iprop(⌜cs.ctx = GoInterface.ok ci⌝ ∗ _root_.Perennial.context.isContext ci cd)

instance cliCtxOk_persistent cs ci cd : Persistent (cliCtxOk (GF := GF) cs ci cd) := by
  unfold cliCtxOk; infer_instance

end wire

/-- **The state after `closeStream`** (from `σ`, not done): done, the status `st`, the trailer `trl`
(the given metadata when it has rows, else the old one), the header channel closed (and, if it was
not, no headers). -/
def cliEndSt [GooseExts] (σ : CliSt) (st : Loc) (trl : GoMap) : CliSt :=
  { σ with state := W32 3, st := st, trl := trl, hcc := true, nh := σ.nh || !σ.hcc }

end EtcdGrove
end Perennial
