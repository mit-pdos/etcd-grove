/-
**A stream's head on a served connection** (#81 group S, stage A rows A3, A7, A9: the grpc model's
`writeEarlyAbort`, `operateHeaders` and `HandleStreams`, `models/grpc/model_transport.go`): the
vocabulary of their specs, over `InvGrpcSrvConn.lean`'s served connection. Internal to grpc (not in
`etc/api/grpc.txt`); definitions and proved laws, no axiom.

* `srvAbortFields http csub c m`: the trailers-only response `writeEarlyAbort` writes for a stream it
  does not dispatch (`:status` the HTTP status, the stream's `content-type`, `grpc-status`,
  `grpc-message`), for a status with no details.
* `srvFrameUpd_reset_free`: a reset of a code other than `REFUSED_STREAM` needs no update from the
  caller (its fact is vacuous), as the timer's `CANCEL` and the `PROTOCOL_ERROR` resets of
  `operateHeaders` and the `STREAM_CLOSED` reset of `HandleStreams`.
* `srvBlockUpd_abort_free`: an early abort's trailer whose code is not `OK` and whose message starts
  with a byte `encodeGrpcMessage` keeps other than `e` (every message `operateHeaders` makes) needs no
  update either: its fact is vacuous (`trailerEnd = none`: no handler description starts that way).
* `OHAcc`, `ohStep`, `ohRun`, `ohFinalMd`: the pure model of `operateHeaders`' loop over the head's
  fields and of its `:authority`/`host` fix-up.
* `srvStreamHIE s I E`: `srvStreamH s` at the queue's and the state's meanings `I`, `E` (what
  `operateHeaders` makes and `HandleStreams` puts items with); `srvStreamOwn`, `srvCtxIs`: the
  dispatched stream's other fields and its context.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcSrvConn
public import Proof.google_golang_org.grpc.internal.grpcutil.Defs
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

/-- **The fields of an early abort** (`writeEarlyAbort`, http2Server's): `:status` the HTTP status
`http` (`strconv.Itoa(int(http))`), the stream's `content-type`, `grpc-status` the code `c` and
`grpc-message` the message `m` (`encodeGrpcMessage`); no `grpc-status-details-bin` (a status with no
details, `srvStatusNoDetails`). -/
def srvAbortFields (http : w32) (csub : GoString) (c : w32) (m : GoString) :
    List google_golang_org.grpc.headerField :=
  [google_golang_org.grpc.headerField.mk go!":status" (srvCodeStr http),
   google_golang_org.grpc.headerField.mk go!"content-type" (grpcHdr.contentTypeOf csub),
   google_golang_org.grpc.headerField.mk go!"grpc-status" (srvCodeStr c),
   google_golang_org.grpc.headerField.mk go!"grpc-message" (grpcHdr.grpcMsgEnc m)]

/-- **A reset of a code other than `REFUSED_STREAM` needs nothing** (its fact, `srvFrameOkAt`, is
vacuous, and it pushes no response). -/
theorem srvFrameUpd_reset_free (Svc : GrpcSvc GF) (sc : SrvConn) (γ : SrvConnNames) (c : Nat)
    (hc : c ≠ errCodeRefusedStream) : ⊢ srvFrameUpd Svc sc γ (.reset c) (iprop(True) : IProp GF) := by
  unfold srvFrameUpd
  iintro %o %dn %_ Hdn
  imodintro
  isplitl []
  · cases o with
    | none => simp only [srvFrameOkOpt]; itrivial
    | some j =>
      simp only [srvFrameOkOpt, srvFrameOkAt]
      imodintro
      iintro %h
      exact absurd h hc
  isplitl [Hdn]
  · simp only [srvDataCount, Nat.add_zero]
    iexact Hdn
  itrivial


/-! ## The early aborts' trailers -/

private theorem runeString_ascii' (c : w8) (h : uint.Z c < 128) :
    go.runeString (sint.Z (W32 (uint.Z c))) = [c] := by
  have hv : sint.Z (W32 (uint.Z c)) = uint.Z c := by word
  rw [hv]
  unfold go.runeString
  have hn : (uint.Z c).toNat = c.toNat := by word
  have h1 : 0 ≤ uint.Z c ∧ (uint.Z c).toNat.isValidChar := by
    refine ⟨by word, ?_⟩
    rw [hn]; left; have : c.toNat < 128 := by word
    omega
  rw [if_pos h1, hn]
  have hc : c.toNat < 128 := by word
  have hval : (Char.ofNat c.toNat).val.toNat = c.toNat := by
    rw [Char.ofNat, dif_pos (Or.inl (by omega))]
    simp [Char.ofNatAux]
  unfold String.utf8EncodeChar
  rw [hval, if_pos (by omega)]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, _root_.and_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  omega

/-- `utf8Fix` keeps a leading ASCII byte. -/
theorem utf8Fix_cons_ascii (c : w8) (rest : GoString) (hc : uint.Z c < 128) :
    grpcHdr.utf8Fix (c :: rest) = c :: grpcHdr.utf8Fix rest := by
  have hd : go.decodeRune (c :: rest) 0 = (W32 (uint.Z c), 1) := by
    unfold go.decodeRune
    simp only [List.drop_zero, List.getD_cons_zero]
    rw [if_pos hc]
  unfold grpcHdr.utf8Fix
  simp only [List.length_cons, grpcHdr.utf8FixN, reduceCtorEq, ↓reduceIte, hd, runeString_ascii' c hc,
    List.drop_one, List.tail_cons, List.cons_append, List.nil_append]

/-- **The first byte of a `grpc-message` decoded** (`grpcMsgDecode (grpcMsgEnc m)`) is `m`'s, when
`encodeGrpcMessage` keeps it (`msgByteOk`). -/
theorem grpcMsgDecode_enc_head (c : w8) (rest : GoString) (hc : grpcHdr.msgByteOk c) :
    (grpcMsgDecode (grpcHdr.grpcMsgEnc (c :: rest))).head? = some c := by
  have h128 : uint.Z c < 128 := by
    have := hc.1; rw [grpcHdr.printable_iff] at this; omega
  have henc : grpcHdr.grpcMsgEnc (c :: rest) = c :: grpcHdr.grpcMsgEnc rest := by
    unfold grpcHdr.grpcMsgEnc
    rw [utf8Fix_cons_ascii c rest h128, List.flatMap_cons]
    unfold grpcHdr.pctByte
    rw [if_pos hc]; rfl
  have h37 : c ≠ 37 := hc.2
  rw [henc]
  generalize grpcHdr.grpcMsgEnc rest = x
  rcases x with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp [grpcMsgDecode]
  · simp [grpcMsgDecode]
  · rw [grpcMsgDecode, if_neg h37]; rfl

/-- Every handler description starts with `e` (`"etcdserver: ..."`) or `t` (`"there is no address available"`, grpc's
old balancer's, among `refusalDescs`). -/
theorem handlerDescs_head (d : GoString) (h : d ∈ handlerDescs) :
    d.head? = some (W8 101) ∨ d.head? = some (W8 116) := by
  have hall : ∀ x ∈ handlerDescs, x.head? = some (W8 101) ∨ x.head? = some (W8 116) := by decide
  exact hall d h

/-- The code's `grpc-status` is not `"0"` for a code `1` to `99`. -/
theorem srvCodeStr_ne_zero (c : w32) (h0 : c ≠ 0) (h1 : uint.Z c < 100) : srvCodeStr c ≠ go!"0" := by
  unfold srvCodeStr _root_.Perennial.internal.strconv.fmtInt
  have hpos : ¬ sint.Z (W64 (uint.Z c)) < 0 := by word
  rw [if_neg hpos]
  have hn : (W64 (uint.Z c)).toNat = c.toNat := by word
  have hc0 : c.toNat ≠ 0 := by intro h; apply h0; word
  by_cases hlt : c.toNat < 10
  · rw [_root_.Perennial.internal.strconv.fmtUint10_lt10 _ (by rw [hn]; exact hlt), hn]
    intro h
    simp only [List.cons.injEq, _root_.and_true] at h
    unfold _root_.Perennial.internal.strconv.digitChar at h
    rw [if_pos hlt] at h
    apply hc0
    have := congrArg BitVec.toNat h
    simp at this; omega
  · rw [_root_.Perennial.internal.strconv.fmtUint10_lt100 _ (by rw [hn]; omega) (by rw [hn]; word)]
    simp

/-- **An early abort's trailer says nothing** (`trailerEnd = none`) when its code is `1` to `99` and its
message starts with a byte `encodeGrpcMessage` keeps, other than `e` and `t`. -/
theorem trailerEnd_abort (http : w32) (csub : GoString) (c : w32) (b : w8) (rest : GoString)
    (h0 : c ≠ 0) (h1 : uint.Z c < 100) (hb : grpcHdr.msgByteOk b) (he : b ≠ W8 101 ∧ b ≠ W8 116) :
    trailerEnd (hfPairs (srvAbortFields http csub c (b :: rest))) = none := by
  unfold trailerEnd fieldLast fieldVals
  simp only [hfPairs, srvAbortFields, List.map_cons, List.map_nil]
  have hst : (decide ((go!"grpc-status" : GoString) = go!":status")) = false := by decide
  simp (config := { decide := true }) only [List.filter_cons, List.filter_nil, List.map_cons,
    List.map_nil, List.getLast?_singleton, decide_eq_true_eq, ↓reduceIte, Option.some.injEq]
  rw [if_neg (srvCodeStr_ne_zero c h0 h1)]
  rw [if_neg]
  intro hm
  have := handlerDescs_head _ hm
  rw [grpcMsgDecode_enc_head b rest hb] at this
  exact this.elim (fun h => he.1 (Option.some.inj h)) (fun h => he.2 (Option.some.inj h))

/-- **The update of an early abort's trailer is free** (see `trailerEnd_abort`). -/
theorem srvBlockUpd_abort_free (Svc : GrpcSvc GF) (sc : SrvConn) (γ : SrvConnNames) (http : w32)
    (csub : GoString) (c : w32) (b : w8) (rest : GoString)
    (h0 : c ≠ 0) (h1 : uint.Z c < 100) (hb : grpcHdr.msgByteOk b) (he : b ≠ W8 101 ∧ b ≠ W8 116) :
    ⊢ srvBlockUpd Svc sc γ frameTrailer (srvAbortFields http csub c (b :: rest))
        (fun _ => (iprop(True) : IProp GF)) := by
  unfold srvBlockUpd
  iintro %f %hf %o %dn %_ Hdn
  imodintro
  have hte := trailerEnd_abort http csub c b rest h0 h1 hb he
  isplitl []
  · cases o with
    | none => simp only [srvFrameOkOpt]; itrivial
    | some j =>
      simp only [srvFrameOkOpt]
      rcases hf with ⟨-, (⟨hk, -⟩ | ⟨-, rfl⟩)⟩ | ⟨-, rfl⟩
      · exact absurd hk (by decide)
      · simp only [srvFrameOkAt]
        imodintro
        iintro %o' %ho'
        rw [hte] at ho'; cases ho'
      · simp only [srvFrameOkAt]; itrivial
  isplitl [Hdn]
  · rcases hf with ⟨-, (⟨hk, -⟩ | ⟨-, rfl⟩)⟩ | ⟨-, rfl⟩
    · exact absurd hk (by decide)
    · simp only [srvDataCount, Nat.add_zero]; iexact Hdn
    · simp only [srvDataCount, Nat.add_zero]; iexact Hdn
  itrivial


/-! ## The model of `operateHeaders`' loop -/

/-- A key's values with `v` appended (`mdata[k] = append(mdata[k], v)`). -/
def mdApp (md : GoString → Option (List GoString)) (k v : GoString) : GoString → Option (List GoString) :=
  fun k' => if k' = k then some ((md k).getD [] ++ [v]) else md k'

/-- **What `operateHeaders`' loop has computed** after some of the head's fields: `isGRPC`,
`contentType`, the stream's `contentSubtype`, `clientAdvertisedCompressors`, `recvCompress` and
`method`, `httpMethod`, `timeoutSet`, `timeout`, `protocolError`, whether `headerError` is set, and
`mdata`'s contents. -/
structure OHAcc where
  isGRPC : Bool
  ctype : GoString
  csub : GoString
  cac : GoString
  rcomp : GoString
  hmeth : GoString
  path : GoString
  tset : Bool
  tmo : w64
  perr : Bool
  herr : Bool
  md : GoString → Option (List GoString)

/-- Before the loop. -/
def OHAcc.init : OHAcc :=
  ⟨false, [], [], [], [], [], [], false, W64 0, false, false, fun _ => none⟩

/-- **One field** (`k`, `v`) of the loop's `switch hf.Name`. -/
def ohStep (a : OHAcc) (hf : GoString × GoString) : OHAcc :=
  if hf.1 = go!"content-type" then
    if (grpcutil.contentSubtypeOf hf.2).2 then
      { a with md := mdApp a.md hf.1 hf.2, csub := (grpcutil.contentSubtypeOf hf.2).1, isGRPC := true }
    else { a with ctype := hf.2 }
  else if hf.1 = go!"grpc-accept-encoding" then
    if hf.2 = [] then { a with md := mdApp a.md hf.1 hf.2 }
    else { a with md := mdApp a.md hf.1 hf.2,
                  cac := if a.cac = [] then hf.2 else a.cac ++ go!"," ++ hf.2 }
  else if hf.1 = go!"grpc-encoding" then { a with rcomp := hf.2 }
  else if hf.1 = go!":method" then { a with hmeth := hf.2 }
  else if hf.1 = go!":path" then { a with path := hf.2 }
  else if hf.1 = go!"grpc-timeout" then
    { a with tset := true, tmo := (grpcHdr.timeoutOf hf.2).getD (W64 0),
             herr := a.herr || (grpcHdr.timeoutOf hf.2).isNone }
  else if hf.1 = go!"connection" then { a with perr := true }
  else if grpcHdr.reservedHdr hf.1 ∧ hf.1 ∉ grpcHdr.whitelistedHdrs then a
  else match grpcHdr.mdHdrDec hf.1 hf.2 with
    | none => { a with herr := true }
    | some r => { a with md := mdApp a.md hf.1 r }

/-- The loop over the fields `fs`. -/
def ohRun (fs : List (GoString × GoString)) : OHAcc := fs.foldl ohStep OHAcc.init

/-- **`mdata` after the `:authority`/`host` fix-up**: with no `:authority` value, `host`'s values
renamed to `:authority`; otherwise `host` dropped. -/
def ohFinalMd (md : GoString → Option (List GoString)) : GoString → Option (List GoString) :=
  if ((md go!":authority").getD []).length = 0 then
    match md go!"host" with
    | some h => fun k => if k = go!":authority" then some h else if k = go!"host" then none else md k
    | none => md
  else fun k => if k = go!"host" then none else md k

/-! ## The dispatched stream -/

/-- **`srvStreamH s` at the queue's and the state's meanings `I`, `E`**: what `operateHeaders`
makes of the caller's meanings, with which `HandleStreams` puts items and moves the state. -/
def srvStreamHIE (s : Loc) (I : List google_golang_org.grpc.recvMsg → IProp GF)
    (E : w32 → IProp GF) : IProp GF :=
  iprop(∃ (q : Loc) (cf : GoFunc),
    structFieldRef google_golang_org.grpc.serverTransportStream go!"recv" s ↦□ q ∗ isRecvQueue q I ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"cancel" s ↦□ cf ∗
      cancelFnOk cf ∗
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"mu" s)
      (srvStateLk s E)) ∗
    □ (∀ (st : w32) (err : GoInterface), ⌜st ≠ W32 3 ∧ srvEndErr err⌝ -∗ E st ={⊤}=∗
        E (W32 3) ∗ ∀ items, I items ={⊤}=∗ I (items ++ [endItem err])))

instance srvStreamHIE_persistent (s : Loc) I E : Persistent (srvStreamHIE (GF := GF) s I E) := by
  unfold srvStreamHIE; infer_instance

theorem srvStreamHIE_H (s : Loc) I E : srvStreamHIE (GF := GF) s I E ⊢ srvStreamH s := by
  unfold srvStreamHIE srvStreamH
  iintro #⟨%q, %cf, #Hq, #Hqi, #Hc, #Hcf, #Hm, #Hlaw⟩
  iexists q, I, cf, E
  iframe #

/-- **The dispatched stream's context `ci`** (made from the connection's `ctx`): a context `ctx'` of
`ctx` (`WithCancel`'s or `WithTimeout`'s), and either `ci` is it and the metadata `f` is empty, or `ci`
is the `*valueCtx` over it at grpc's `mdIncomingKey{}` holding the transport's frozen `MD` of `f`
(`NewIncomingContext`). -/
def srvCtxIs (ctx ci : GoInterfaceOk) (f : GoString → Option (List GoString)) : IProp GF :=
  iprop(∃ (ctx' : GoInterfaceOk) (cd' : _root_.Perennial.context.ContextDesc (IProp GF)),
    _root_.Perennial.context.isContext ctx' cd' ∗ _root_.Perennial.context.ctxValueFrom ctx ctx' ∗
    ((⌜ci = ctx' ∧ ∀ k, f k = none⌝) ∨
     ∃ (q : Loc) (v : GoInterface),
       ⌜ci = ⟨go.GoType.PointerType _root_.Perennial.context.valueCtx.ty, #q⟩⌝ ∗
       _root_.Perennial.context.vctxField q ↦□ (GoInterface.ok ctx') ∗
       structFieldRef _root_.Perennial.context.valueCtx go!"key" q ↦□ metadata.mdIncomingKeyAny ∗
       structFieldRef _root_.Perennial.context.valueCtx go!"val" q ↦□ v ∗
       metadata.transportMDRaw v f))

instance srvCtxIs_persistent (ctx ci : GoInterfaceOk) (f : GoString → Option (List GoString)) :
    Persistent (srvCtxIs (GF := GF) ctx ci f) := by
  unfold srvCtxIs; infer_instance

/-- **The dispatched stream's other fields** (exclusive: the handler's), as the loop `a` left them, its
context `srvCtxIs` of the connection's `ctx` at `a`'s final metadata, and its header lock. -/
def srvStreamOwn (s t : Loc) (ctx : GoInterfaceOk) (a : OHAcc) : IProp GF :=
  iprop(∃ (ci : GoInterfaceOk) (hwl : w64),
    structFieldRef google_golang_org.grpc.serverTransportStream go!"st" s ↦ t ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"ctx" s ↦ GoInterface.ok ci ∗
    srvCtxIs ctx ci (ohFinalMd a.md) ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"method" s ↦ a.path ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" s ↦ a.csub ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"recvCompress" s ↦ a.rcomp ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"sendCompress" s ↦ ([] : GoString) ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"clientAdvertisedCompressors" s ↦
      a.cac ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"pending" s ↦
      zero_val google_golang_org.grpc.recvMsg ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"havePending" s ↦ false ∗
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.serverTransportStream go!"hdrMu" s)
      (srvHdrLk s)) ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"headerWireLength" s ↦ hwl ∗
    ⌜0 ≤ sint.Z hwl⌝)


/-! ## `mdata` while the loop builds it -/

/-- **The map `mp` holds the metadata `md`** (owned): its slices hold each key's values, with their
capacity. -/
def mdOwn (mp : Loc) (md : GoString → Option (List GoString)) : IProp GF :=
  iprop(∃ ms : GMap GoString GoSlice, mp ↦$ ms ∗
    ([∗map] k ↦ sl ∈ ms, sl ↦* ((md k).getD []) ∗ ownSliceCap GoString sl (DFrac.own 1)) ∗
    ⌜∀ k, (ms !! k).isSome = (md k).isSome⌝)

theorem mdOwn_empty (mp : Loc) :
    mp ↦$ (∅ : GMap GoString GoSlice) ⊢ mdOwn (GF := GF) mp (fun _ => none) := by
  iintro Hm
  unfold mdOwn
  iexists ∅
  iframe Hm
  isplitl
  · iapply BigSepM.bigSepM_empty.2; iempintro
  · ipureintro; intro k; rfl

/-- **One key of `mdata`**: the map, the key's slice (`nil` when absent) with its values, and, for a new
slice of new values stored at the key, the map holding them. -/
theorem mdOwn_acc (mp : Loc) (md : GoString → Option (List GoString)) (k : GoString) :
    mdOwn (GF := GF) mp md ⊢ ∃ ms : GMap GoString GoSlice, mp ↦$ ms ∗
      ((ms !! k).getD (zero_val GoSlice)) ↦* ((md k).getD []) ∗
      ownSliceCap GoString ((ms !! k).getD (zero_val GoSlice)) (DFrac.own 1) ∗
      ∀ (sl' : GoSlice) (vs : List GoString), sl' ↦* vs -∗ ownSliceCap GoString sl' (DFrac.own 1) -∗
        mp ↦$ (<[k := sl']> ms) -∗
        mdOwn mp (fun k' => if k' = k then some vs else md k') := by
  unfold mdOwn
  iintro ⟨%ms, Hm, Hb, %Hdom⟩
  iexists ms
  iframe Hm
  have hother : ∀ (m : GMap GoString GoSlice) (vs : List GoString),
      ([∗map] k' ↦ sl ∈ GMap.delete k m, sl ↦* ((md k').getD []) ∗
          ownSliceCap GoString sl (DFrac.own 1)) ⊢
        [∗map] k' ↦ sl ∈ GMap.delete k m,
          sl ↦* (((fun k'' => if k'' = k then some vs else md k'') k').getD []) ∗
          ownSliceCap (GF := GF) GoString sl (DFrac.own 1) := by
    intro m vs
    apply BigSepM.bigSepM_mono
    intro k' sl h
    have hk : k' ≠ k := by
      intro e; subst e
      have : (GMap.delete k' m) !! k' = none := GMap.lookup_delete m k'
      simp_all [get?]
    simp only [if_neg hk]; exact .rfl
  cases hk : ms !! k with
  | some sl =>
    have hsl : get? ms k = some sl := hk
    icases (BigSepM.bigSepM_delete hsl).1 $$ Hb with ⟨⟨Hsl, Hcap⟩, Hrest⟩
    have hmd : ∃ vs0, md k = some vs0 := by
      have := Hdom k; rw [hk] at this
      cases h : md k with
      | none => rw [h] at this; cases this
      | some v => exact ⟨v, rfl⟩
    simp only [Option.getD_some]
    iframe Hsl Hcap
    iintro %sl' %vs Hsl' Hcap' Hm'
    iexists _
    iframe Hm'
    isplitl
    · iapply (BigSepM.bigSepM_insert_delete).2
      isplitl [Hsl' Hcap']
      · simp only [↓reduceIte, Option.getD_some]; iframe
      · iapply hother $$ Hrest
    · ipureintro; intro k'
      by_cases e : k' = k
      · subst e; simp
      · simp only [if_neg e, GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact Hdom k'
  | none =>
    have hmd : md k = none := by
      have := Hdom k; rw [hk] at this
      cases h : md k with
      | none => rfl
      | some v => rw [h] at this; cases this
    simp only [Option.getD_none, hmd]
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    iintro %sl' %vs Hsl' Hcap' Hm'
    iexists _
    iframe Hm'
    isplitl
    · iapply (BigSepM.bigSepM_insert_delete).2
      isplitl [Hsl' Hcap']
      · simp only [↓reduceIte, Option.getD_some]; iframe
      · iapply hother
        have hdel : GMap.delete k ms = ms := by
          apply GMap.map_eq; intro k'
          by_cases e : k = k'
          · subst e; rw [GMap.lookup_delete, hk]
          · rw [GMap.lookup_delete_ne _ e]
        rw [hdel]; iexact Hb
    · ipureintro; intro k'
      by_cases e : k' = k
      · subst e; simp
      · simp only [if_neg e, GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact Hdom k'


/-- One more field of the loop. -/
theorem ohRun_take_succ (hs : List google_golang_org.grpc.headerField) (i : Nat)
    (x : google_golang_org.grpc.headerField) (hx : hs[i]? = some x) :
    ohRun (hfPairs (hs.take (i + 1))) = ohStep (ohRun (hfPairs (hs.take i))) (x.Name', x.Value') := by
  have hi : i < hs.length := (List.getElem?_eq_some_iff.1 hx).1
  rw [List.take_add_one, hx]
  simp [ohRun, hfPairs, List.foldl_append]

/-- **`headerError`'s cell holds `he`, set exactly when the loop says** (`herr`): `nil`, or a status of
code `Internal` with no details whose message starts with `m` (`"malformed ..."`). -/
def srvHerrIs (he : Loc) (b : Bool) : IProp GF :=
  iprop((⌜he = null ∧ b = false⌝) ∨
    (⌜b = true⌝ ∗ ∃ (m rest : GoString), status.statusAt he (W32 13) m ∗ srvStatusNoDetails he ∗
      ⌜m = W8 109 :: rest⌝))

/-- **The loop's state after the fields that made `a`**: the locals and the stream's fields it
writes, and `mdata` (`mdOwn`), whose keys are lower case and values non-empty. -/
def ohLoopInv (sp mp hfp isGRPCp ctypep hmethp tsetp tmop perrp herrp : Loc) (a : OHAcc) :
    IProp GF :=
  iprop(∃ (h : google_golang_org.grpc.headerField) (he : Loc),
    hfp ↦ h ∗ isGRPCp ↦ a.isGRPC ∗ ctypep ↦ a.ctype ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"contentSubtype" sp ↦ a.csub ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"clientAdvertisedCompressors" sp ↦
      a.cac ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"recvCompress" sp ↦ a.rcomp ∗
    structFieldRef google_golang_org.grpc.serverTransportStream go!"method" sp ↦ a.path ∗
    hmethp ↦ a.hmeth ∗ tsetp ↦ a.tset ∗ tmop ↦ a.tmo ∗ perrp ↦ a.perr ∗
    herrp ↦ he ∗ srvHerrIs he a.herr ∗ mdOwn mp a.md ∗
    ⌜∀ k vs, a.md k = some vs → vs ≠ [] ∧ metadata.rawKeyLower k⌝)


section loop
attribute [-instance] pure_wp_slice_for_range

/-- **A range loop over a slice the loop only reads, whose body may `continue`** (`for i, x := range
s { body }`; `grpc.mem.wp_slice_range_ro` with `continue`): `P i` before the `i`-th iteration. -/
theorem grpc.wp_slice_range_rc {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (t : go.GoType) [IntoValTyped (GF := GF) V t] (sl : GoSlice) (vs : List V) (dq : DFrac)
    (body : GoFunc) (P : Nat → IProp GF) (Φ : val → IProp GF) :
    sl ↦*{dq} vs -∗ P 0 -∗
    □ (∀ (i : Nat) (x : V), ⌜vs[i]? = some x⌝ -∗ P i -∗ sl ↦*{dq} vs -∗
        WP (App (App (Val #body) (Val #(W64 i))) (Val #x))
          {{ bv, ⌜bv = executeVal ∨ bv = continueVal⌝ ∗ P (i + 1) ∗ sl ↦*{dq} vs }}) -∗
    (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) -∗
    WP (App (App (Val (slice.forRange t)) (Val #sl)) (Val #body)) {{ Φ }} := by
  iintro Hs HP #Hiter HΦ
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  unfold slice.forRange
  wp_auto
  ihave Hinv : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 j ∗ "HP" ∷ P j ∗ "Hs" ∷ sl ↦*{dq} vs ∗
      "HΦ" ∷ (P vs.length -∗ sl ↦*{dq} vs -∗ Φ executeVal) ∗ "%Hj" ∷ ⌜j ≤ vs.length⌝ :
      IProp GF) $$ [i HP Hs HΦ]
  · iexists 0
    iframe
    ipureintro; omega
  wp_for Hinv
  by_cases hj : j < vs.length
  · have hc : sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_true hc, ↓reduceIte]
    wp_auto
    have h0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsj : (sint.Z (W64 (j : Int))).toNat = j := by word
    obtain ⟨x, hx⟩ : ∃ x, vs[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
    wp_apply (wp_load_slice_index (t := t) sl (sint.Z (W64 (j : Int))) vs dq x h0) $$ [Hs] as Hs
    · iframe; ipureintro; rw [hsj]; exact hx
    iapply wp_wand $$ (Hiter $$ %j %x %hx HP Hs)
    iintro %bv ⟨%hbv, HP, Hs⟩
    have hw : W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) := by word
    have hj1 : j + 1 ≤ vs.length := hj
    rcases hbv with rfl | rfl
    · iapply wp_for_post_do
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
    · iapply wp_for_post_continue
      wp_auto
      iframe
      iexists (j + 1)
      rw [hw]
      iframe
      ipureintro; exact hj1
  · have hc : ¬ sint.Z (W64 (j : Int)) < sint.Z sl.len := by word
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    have hjl : j = vs.length := by omega
    subst hjl
    iapply HΦ $$ HP Hs

end loop


/-- Appending to a lower-case key keeps the metadata's keys lower case and its value lists non-empty. -/
theorem mdApp_ok (md : GoString → Option (List GoString)) (k v : GoString)
    (hk : metadata.rawKeyLower k)
    (h : ∀ k vs, md k = some vs → vs ≠ [] ∧ metadata.rawKeyLower k) :
    ∀ k' vs, mdApp md k v k' = some vs → vs ≠ [] ∧ metadata.rawKeyLower k' := by
  intro k' vs hv
  unfold mdApp at hv
  by_cases e : k' = k
  · subst e; simp only [↓reduceIte, Option.some.injEq] at hv
    subst hv; exact ⟨by simp, hk⟩
  · simp only [e, ↓reduceIte] at hv; exact h k' vs hv


/-- **A key's slice in `mdata`, read** (`mdata[k]`, `len(mdata[k])`): the map, the slice at `k` (`nil`
when absent) of as many elements as `k`'s values, and the map back. -/
theorem mdOwn_lookup (mp : Loc) (md : GoString → Option (List GoString)) (k : GoString) :
    mdOwn (GF := GF) mp md ⊢ ∃ ms : GMap GoString GoSlice, mp ↦$ ms ∗
      ⌜sint.nat ((ms !! k).getD (zero_val GoSlice)).len = ((md k).getD []).length ∧
        (ms !! k).isSome = (md k).isSome ∧ 0 ≤ sint.Z ((ms !! k).getD (zero_val GoSlice)).len⌝ ∗
      (mp ↦$ ms -∗ mdOwn mp md) := by
  unfold mdOwn
  iintro ⟨%ms, Hm, Hb, %Hdom⟩
  iexists ms
  iframe Hm
  cases hk : ms !! k with
  | some sl =>
    have hsl : get? ms k = some sl := hk
    icases (BigSepM.bigSepM_lookup_acc hsl).1 $$ Hb with ⟨⟨Hsl, Hcap⟩, Hbk⟩
    ihave %Hl := ownSlice_len _ _ _ $$ Hsl
    ihave Hb := Hbk $$ [Hsl Hcap]
    · iframe
    isplitl []
    · ipureintro
      refine ⟨by simp only [Option.getD_some]; omega, ?_, by simp only [Option.getD_some]; exact Hl.2⟩
      have := Hdom k; rw [hk] at this; exact this
    iintro Hm
    iexists ms
    iframe
    ipureintro; exact Hdom
  | none =>
    have hmd : md k = none := by
      have := Hdom k; rw [hk] at this
      cases h : md k with
      | none => rfl
      | some v => rw [h] at this; cases this
    isplitl []
    · ipureintro
      simp only [Option.getD_none, hmd, List.length_nil, Option.isSome_none, and_true]
      exact ⟨rfl, by decide⟩
    iintro Hm
    iexists ms
    iframe
    ipureintro; exact Hdom

/-- **`delete(mdata, "host")`**. -/
theorem mdOwn_delete (mp : Loc) (md : GoString → Option (List GoString)) (k : GoString) :
    mdOwn (GF := GF) mp md ⊢ ∃ ms : GMap GoString GoSlice, mp ↦$ ms ∗
      (mp ↦$ (GMap.delete k ms) -∗ mdOwn mp (fun k' => if k' = k then none else md k')) := by
  unfold mdOwn
  iintro ⟨%ms, Hm, Hb, %Hdom⟩
  iexists ms
  iframe Hm
  iintro Hm
  iexists _
  iframe Hm
  have hother : ([∗map] k' ↦ sl ∈ GMap.delete k ms, sl ↦* ((md k').getD []) ∗
          ownSliceCap GoString sl (DFrac.own 1)) ⊢
        [∗map] k' ↦ sl ∈ GMap.delete k ms,
          sl ↦* (((fun k'' => if k'' = k then none else md k'') k').getD []) ∗
          ownSliceCap (GF := GF) GoString sl (DFrac.own 1) := by
    apply BigSepM.bigSepM_mono
    intro k' sl h
    have hk : k' ≠ k := by
      intro e; subst e
      have : (GMap.delete k' ms) !! k' = none := GMap.lookup_delete ms k'
      simp_all [get?]
    simp only [if_neg hk]; exact .rfl
  isplitl
  · iapply hother
    cases hk : ms !! k with
    | some sl =>
      have hsl : get? ms k = some sl := hk
      icases (BigSepM.bigSepM_delete hsl).1 $$ Hb with ⟨-, Hrest⟩
      iexact Hrest
    | none =>
      have hdel : GMap.delete k ms = ms := by
        apply GMap.map_eq; intro k'
        by_cases e : k = k'
        · subst e; rw [GMap.lookup_delete, hk]
        · rw [GMap.lookup_delete_ne _ e]
      rw [hdel]; iexact Hb
  · ipureintro; intro k'
    by_cases e : k' = k
    · subst e; simp [GMap.lookup_delete]
    · simp only [if_neg e, GMap.lookup_delete_ne _ (Ne.symm e)]; exact Hdom k'

/-- **`mdata[":authority"] = host; delete(mdata, "host")`** (`k := ":authority"`, `k' := "host"`): with
no value at `k` and some at `k'`, `k'`'s slice moves to `k`. -/
theorem mdOwn_move (mp : Loc) (md : GoString → Option (List GoString)) (k k' : GoString)
    (hne : k ≠ k') (hk : md k = none) (hk' : (md k').isSome) :
    mdOwn (GF := GF) mp md ⊢ ∃ ms : GMap GoString GoSlice, mp ↦$ ms ∗
      ⌜(ms !! k').isSome⌝ ∗
      (mp ↦$ (GMap.delete k' (<[k := (ms !! k').getD (zero_val GoSlice)]> ms)) -∗
        mdOwn mp (fun x => if x = k then md k' else if x = k' then none else md x)) := by
  unfold mdOwn
  iintro ⟨%ms, Hm, Hb, %Hdom⟩
  iexists ms
  iframe Hm
  have hsome : (ms !! k').isSome := by rw [Hdom]; exact hk'
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 hsome
  have hmsk : ms !! k = none := by
    have := Hdom k; rw [hk] at this
    cases h : ms !! k with
    | none => rfl
    | some _ => rw [h] at this; cases this
  isplitl []
  · ipureintro; exact hsome
  iintro Hm
  have hM : GMap.delete k' (<[k := (ms !! k').getD (zero_val GoSlice)]> ms) =
      <[k := sl]> (GMap.delete k' ms) := by
    apply GMap.map_eq; intro x
    rw [hsl]
    simp only [Option.getD_some, GMap.lookup_insert_eq_iff, GMap.lookup_delete_iff]
    by_cases e1 : k' = x <;> by_cases e2 : k = x <;> simp_all
  rw [hM]
  have hsl' : get? ms k' = some sl := hsl
  icases (BigSepM.bigSepM_delete hsl').1 $$ Hb with ⟨Hk', Hrest⟩
  iexists _
  iframe Hm
  isplitl
  · iapply (BigSepM.bigSepM_insert (by
      show (GMap.delete k' ms) !! k = none
      rw [GMap.lookup_delete_ne _ hne.symm]; exact hmsk)).2
    isplitl [Hk']
    · simp only [↓reduceIte]; iexact Hk'
    · iapply BigSepM.bigSepM_mono _ $$ Hrest
      intro x sl0 h
      have h' : (GMap.delete k' ms) !! x = some sl0 := h
      have hx' : x ≠ k' := by
        intro e; subst e
        rw [GMap.lookup_delete] at h'; cases h'
      have hx : x ≠ k := by
        intro e; subst e
        rw [GMap.lookup_delete_ne _ hne.symm, hmsk] at h'; cases h'
      simp only [if_neg hx, if_neg hx']; exact .rfl
  · ipureintro; intro x
    simp only [GMap.lookup_insert_eq_iff, GMap.lookup_delete_iff]
    by_cases e2 : x = k
    · subst e2; simp [hk']
    · by_cases e1 : x = k'
      · subst e1; simp [e2, hne]
      · simp only [if_neg e2, if_neg e1, if_neg (Ne.symm e2), if_neg (Ne.symm e1)]; exact Hdom x

/-- **`mdata` frozen** (`NewIncomingContext`'s argument, never written after): the transport's read-only
`MD` of `md` (`metadata.transportMDRaw`), given its keys lower case and values non-empty. -/
theorem mdOwn_freeze (mp : Loc) (md : GoString → Option (List GoString))
    (h : ∀ k vs, md k = some vs → vs ≠ [] ∧ metadata.rawKeyLower k) :
    mdOwn (GF := GF) mp md ⊢ |==> metadata.transportMDRaw
      (interface.mkOk google_golang_org.grpc.metadata.MD.ty #mp) md := by
  unfold mdOwn metadata.transportMDRaw
  iintro ⟨%ms, Hm, Hb, %Hdom⟩
  imod ownMap_persist _ _ _ $$ Hm with #Hm
  ihave Hb2 : [∗map] k ↦ sl ∈ ms, |==> sl ↦*□ ((md k).getD []) $$ [Hb]
  · iapply BigSepM.bigSepM_mono _ $$ Hb
    intro k sl _
    iintro ⟨Hs, -⟩
    iapply ownSlice_persist $$ Hs
  imod BigSepM.bigSepM_bupd _ $$ Hb2 with #Hb2
  imodintro
  imodintro
  iexists mp, ms
  isplitl []
  · ipureintro; rfl
  iframe #
  ipureintro
  refine ⟨Hdom, fun k vs hv => ⟨(h k vs hv).2, (h k vs hv).1⟩⟩


/-- `srvBlockUpd_abort_free` for a message given by its first byte. -/
theorem srvBlockUpd_abort_free' (Svc : GrpcSvc GF) (sc : SrvConn) (γ : SrvConnNames) (http : w32)
    (csub : GoString) (c : w32) (m : GoString) (b : w8) (hm : m.head? = some b)
    (h0 : c ≠ 0) (h1 : uint.Z c < 100) (hb : grpcHdr.msgByteOk b) (he : b ≠ W8 101 ∧ b ≠ W8 116) :
    ⊢ srvBlockUpd Svc sc γ frameTrailer (srvAbortFields http csub c m)
        (fun _ => (iprop(True) : IProp GF)) := by
  cases m with
  | nil => cases hm
  | cons b' rest =>
    simp only [List.head?_cons, Option.some.injEq] at hm
    subst hm
    exact srvBlockUpd_abort_free Svc sc γ http csub c b' rest h0 h1 hb he


theorem ohFinalMd_move (md : GoString → Option (List GoString)) (h : GoString → Option (List GoString))
    (ha : md go!":authority" = none) (hh : (md go!"host").isSome) :
    ohFinalMd md = fun x => if x = go!":authority" then md go!"host" else if x = go!"host" then none else md x := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh
  unfold ohFinalMd; rw [ha]; simp only [Option.getD_none, List.length_nil, ↓reduceIte, hv]

theorem ohFinalMd_keep (md : GoString → Option (List GoString))
    (ha : md go!":authority" = none) (hh : md go!"host" = none) : ohFinalMd md = md := by
  unfold ohFinalMd; rw [ha]; simp only [Option.getD_none, List.length_nil, ↓reduceIte, hh]

theorem ohFinalMd_del (md : GoString → Option (List GoString))
    (ha : ((md go!":authority").getD []).length ≠ 0) :
    ohFinalMd md = fun x => if x = go!"host" then none else md x := by
  unfold ohFinalMd; rw [if_neg ha]

/-- The fix-up keeps the metadata's keys lower case and values non-empty. -/
theorem ohFinalMd_ok (md : GoString → Option (List GoString))
    (h : ∀ k vs, md k = some vs → vs ≠ [] ∧ metadata.rawKeyLower k) :
    ∀ k vs, ohFinalMd md k = some vs → vs ≠ [] ∧ metadata.rawKeyLower k := by
  intro k vs hv
  unfold ohFinalMd at hv
  by_cases ha : ((md go!":authority").getD []).length = 0
  · rw [if_pos ha] at hv
    cases hh : md go!"host" with
    | none => rw [hh] at hv; exact h k vs hv
    | some hl =>
      rw [hh] at hv
      dsimp only at hv
      by_cases e1 : k = go!":authority"
      · subst e1; simp only [↓reduceIte, Option.some.injEq] at hv; subst hv
        exact ⟨(h _ _ hh).1, by unfold metadata.rawKeyLower; decide⟩
      · rw [if_neg e1] at hv
        by_cases e2 : k = go!"host"
        · rw [if_pos e2] at hv; cases hv
        · rw [if_neg e2] at hv; exact h k vs hv
  · rw [if_neg ha] at hv
    by_cases e2 : k = go!"host"
    · rw [if_pos e2] at hv; cases hv
    · rw [if_neg e2] at hv; exact h k vs hv

end defs

end EtcdGrove
end Perennial
