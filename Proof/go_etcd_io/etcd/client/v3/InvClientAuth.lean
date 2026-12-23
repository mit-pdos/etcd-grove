/-
**A client's authentication** (the auth plan's C1, 2026-10-28; `notes/c1-plan.md`): what
`getToken` needs to fetch and store a token, and the readiness gate on the retry interceptor's
contract. Lean-first (no Rocq counterpart).

**`Authenticate`'s messages**: the request's model is the user name and the password, the
response's the token (`AuthenticateResponse.Token`, which `getToken` stores in the bundle).

**What the token fetch needs** (`clientAuthAt c eps P`, persistent; set before the dial): the
client's token bundle, if any, holding `""` or tokens meeting `P` (`tokenBundleInv`, the
credentials' invariant); its `Token`, `""` or meeting `P`; and, for a client with a user name and
a password (then with a bundle), `Authenticate` registered at its endpoints with a spec whose reply
to that user and password is a token meeting `P` (`authTokReg`). `newClient` chooses `P`; `C1`'s
is `auth.tokIssued γa · u`.

**The readiness gate** (`notes/c1-plan.md`, finding 1, decision (A)): the retry interceptor's
refresh path calls `getToken`, which calls `c.Auth.Authenticate`; `c.Auth` is set only after the
dial. The interceptor's contract is given under `clientReady c conn eps` (`c.Auth` set, over the
connection `conn`, with `clientAuthAt c eps P`), which `newClient` mints after `NewAuth`:
`etcdInterceptorOkG c ic` (the interceptor's, from the dial's setup) and `isEtcdConnG c conn eps`
(the dial's connection), `isEtcdConnG_ready` the ungated `isEtcdConn`. The objects `newClient`
builds before `NewAuth` (its `KV`, `Lease`, `Auth`) are given by their constructors without the
connection's fact (`clientKVAtS`, `kvObjS`, `lessorAtS`, `authObjS`: what `clientKVAt`, `kvObjAt`,
`lessorAt`, `authObjAt` hold but `isEtcdConn`), which `newClient` attaches once the client is ready
(`clientKVAt_of`, `kvObjAt_of`, `lessorAt_of`, `authObjAt_of`): a persistent `kvObjAt` from
`NewKV` would claim the interceptor's contract while a refresh would still find `c.Auth` nil.

**The connection's tokens** (`connTokOk conn P`): what the per-RPC credentials returned to the
connection's attempts is none, or the one key `token` with a token meeting `P` (from
`grpc.NewClient`'s `connCredsOk`, `connTokOk_none`, `connTokOk_one`).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.credentials.Defs
public import Proof.go_etcd_io.etcd.client.v3.InvLessor
public import Perennial.Ghost.DGhostVar
public import Proof.go_etcd_io.etcd.client.v3.InvWatcherCore
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthenticateResponse

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3
open _root_.Perennial.go_etcd_io.etcd.client.v3 (serverStreamingRetryingStream)
open client (watcherIfaceOf watcherConnAt)
open go_etcd_io.etcd.cache.v3 (statusErrOk errCellOk)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## `Authenticate`'s messages -/

/-! ### The messages' stored forms (moved here from the `PerType*` files at phase 7 S2's
interface, 2026-11-24: a `ProtoMsg` holds its `tree`) -/

/-- **The store of an authentication request**: the user's name and password. -/
def authenticateReqTree (m : GoString × GoString) : VTree :=
  .strct etcdserverpb.AuthenticateRequest.ty
    [(go!"Name", go.string), (go!"Password", go.string)] [.leaf #m.1, .leaf #m.2]

/-- **The store of an authentication reply**: its token (its `Header` left `nil`: the model does
not hold it). -/
def authenticateRepTree (t : GoString) : VTree :=
  .strct etcdserverpb.AuthenticateResponse.ty [(go!"Token", go.string)] [.leaf #t]

/-- **A `*pb.AuthenticateRequest`** on the wire: the user's name and password; a decoded copy's
`Password` the handler's own (`EtcdServer.Authenticate` clears it when it returns, the fix of
CVE-2021-28235; C1's review, F1); its encoding below `grpcMsgMax`, the bound the sender proves for `Invoke`
(landing B1 of #91). -/
def pbAuthenticateRequest : ProtoMsg GF where
  ty := etcdserverpb.AuthenticateRequest.ty
  M := GoString × GoString
  tree := authenticateReqTree
  send inp m := iprop(∃ req : etcdserverpb.AuthenticateRequest, inp ↦ req ∗
    ⌜req.Name' = m.1 ∧ req.Password' = m.2 ∧ req.unknownFields' = slice.nil⌝)
  wireLen m := m.1.length + m.2.length + wireSlack
  recv r m := iprop(⌜r ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthenticateRequest go!"Name" r ↦□ m.1 ∗
    ⌜EtcdPb.authenticateReqSize ⟨m.1, m.2, []⟩ < grpcMsgMax⌝)
  recv_persistent _ _ := inferInstance
  recvOwn r m := iprop(structFieldRef etcdserverpb.AuthenticateRequest go!"Password" r ↦ m.2)
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateRequest))
  own l := iprop(∃ v : etcdserverpb.AuthenticateRequest, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- **A `*pb.AuthenticateResponse`** on the wire: its token; the sender's is frozen
(`EtcdPb.authenticateRespRoC`: its `Header` and the header's fields, its `Token`, read-only, both levels'
hidden cells in protobuf's invariant, as `pbRangeResponse`'s `rangeRespMsg`) with no unknown fields
(the stage A Freeze review's A2: the server's is fresh). Until 2026-12-05 the sender's was owned and
held nothing of its `Header` (#81 R-W D10, ledger 2026-12-05). -/
def pbAuthenticateResponse : ProtoMsg GF where
  ty := etcdserverpb.AuthenticateResponse.ty
  M := GoString
  tree := authenticateRepTree
  send r t := iprop(∃ c : EtcdPb.AuthenticateRespC, EtcdPb.authenticateRespRoC r c ∗ ⌜c.token = t ∧ c.uf = []⌝)
  recv r t := iprop(⌜r ≠ null⌝ ∗
    structFieldRef etcdserverpb.AuthenticateResponse go!"Token" r ↦□ t)
  recv_persistent _ _ := inferInstance
  blank l := iprop(l ↦ (zero_val etcdserverpb.AuthenticateResponse))
  own l := iprop(∃ v : etcdserverpb.AuthenticateResponse, l ↦ v)
  blank_own l := by iintro H; iexists _; iexact H

/-- `pbAuthenticateResponse`: a type etcd's log interceptor does not read. -/
theorem pbAuthenticateResponse_notKv : ¬ kvRespTy (pbAuthenticateResponse (GF := GF)).ty := by
  simp [kvRespTy, pbAuthenticateResponse, etcdserverpb.AuthenticateResponse.ty, etcdserverpb.RangeResponse.ty,
    etcdserverpb.PutResponse.ty, etcdserverpb.DeleteRangeResponse.ty, etcdserverpb.TxnResponse.ty]

/-- `Authenticate`'s method name. -/
def authnMethod : GoString := go!"/etcdserverpb.Auth/Authenticate"

/-- **The outcome of an `Authenticate` call** (the retry client's, the `*authClient`'s): `nil`
and a response whose token `t` meets `Q t`; or a client error that grpc's `status` accepts and no
response (as `authCallOut`). -/
def authnCallOut (Q : GoString → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ t, pbAuthenticateResponse.recv resp t ∗ Q t) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err))

/-- **`Authenticate` gives `u`'s tokens meeting `P`** at the endpoints `eps` (persistent): the
method is registered there with a spec whose reply to `(u, pw)`, at any attempt, is a token
meeting `P`, and whose errors have none of the descriptions `Authenticate` never answers (`authnNeverDescs`; since
2026-12-22, #101 item 6: a token refresh's error is told from an attempt's by it, `notRefreshDesc`). -/
def authTokReg (eps : List GoString) (u pw : GoString) (P : GoString → IProp GF) : IProp GF :=
  iprop(∃ Spec : GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse,
    isGrpcRpcsMd eps authnMethod Spec ∗
    □ ▷ ∀ md, Spec md (u, pw) (fun t => iprop(□ P t)) (fun d => iprop(⌜d ∉ authnNeverDescs⌝)))

instance authTokReg_persistent (eps : List GoString) (u pw : GoString) (P : GoString → IProp GF) :
    Persistent (authTokReg eps u pw P) := by
  unfold authTokReg; infer_instance

/-- `authnCallOut` with the call's error outcome at the descriptions no token refresh has (`directOut`; #101 item 6, 2026-12-21). -/
def authnCallOutE (Q : GoString → IProp GF) (Ψe : GoString → IProp GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ t, pbAuthenticateResponse.recv resp t ∗ Q t) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err ∗ directOut Ψe err))

/-- **The outcome of the `*authClient`'s `Authenticate`** (#101 item 6), whose error went through `ContextError`: it has a
description `d`, at `ErrAuthNotEnabled`'s it is that variable's value (what `errors.Is` finds), and at one of `directDescs` the
caller's outcome `Ψe d`. -/
def authnApiOut (Q : GoString → IProp GF) (Ψe : GoString → IProp GF) (resp : Loc)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ t, pbAuthenticateResponse.recv resp t ∗ Q t) ∨
    (⌜err ≠ GoInterface.nil ∧ clientErr err ∧ resp = null⌝ ∗ statusErrOk err ∗ errCellOk err ∗
      ∃ d : GoString, go_etcd_io.etcd.cache.v3.descIs err d ∗
        (⌜d ≠ go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ ∨ etcdErrorVarLaw err d) ∗
        (⌜d ∈ directDescs⌝ -∗ Ψe d)))

/-- **`Authenticate` gives `F`** at the endpoints `eps` (persistent; #101 item 6): the method is registered there with a spec
whose reply to `(u, pw)`, at any attempt, is a token meeting `P`, with `F`, and whose `ErrAuthNotEnabled` comes with `F` too, its errors as `authTokReg`'s:
the fact a client built with these credentials rests on. (`F` for the old-password check: at a log extending the caller's
prefix, auth is off or `pw` matches `u`'s stored hash.) -/
def authTokRegF (eps : List GoString) (u pw : GoString) (P : GoString → IProp GF) (F : IProp GF) : IProp GF :=
  iprop(∃ Spec : GrpcSpecMd (GF := GF) pbAuthenticateRequest pbAuthenticateResponse,
    isGrpcRpcsMd eps authnMethod Spec ∗
    □ ▷ ∀ md, Spec md (u, pw) (fun t => iprop(□ P t ∗ □ F))
      (fun d => iprop(⌜d ∉ authnNeverDescs⌝ ∗ (⌜d = go_etcd_io.etcd.cache.v3.authNotEnabledDesc⌝ -∗ □ F))))

instance authTokRegF_persistent (eps : List GoString) (u pw : GoString) (P : GoString → IProp GF) (F : IProp GF) :
    Persistent (authTokRegF eps u pw P F) := by
  unfold authTokRegF; infer_instance

/-! ## What the token fetch needs -/

/-- **What `getToken` reads of the `*Client` `c` and relies on** (persistent; see the file
header; since 2026-10-30 the credentials fit a gRPC message, `strsSizeOk`, from `clientAuthPre`). -/
def clientAuthAt (c : Loc) (eps : List GoString) (P : GoString → IProp GF) : IProp GF :=
  iprop(∃ (u pw tok : GoString) (atb : GoInterface),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Username" c ↦□ u ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Password" c ↦□ pw ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Token" c ↦□ tok ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"authTokenBundle" c ↦□ atb ∗
    (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗ (⌜tok = go!""⌝ ∨ □ P tok) ∗
    (⌜u = go!"" ∨ pw = go!""⌝ ∨
      ⌜atb ≠ GoInterface.nil⌝ ∗ client.ctxErrClientAll ∗ authTokReg eps u pw P ∗
      ⌜strsSizeOk [u, pw]⌝))

instance clientAuthAt_persistent (c : Loc) (eps : List GoString) (P : GoString → IProp GF) :
    Persistent (clientAuthAt c eps P) := by
  unfold clientAuthAt; infer_instance

theorem tokenBundleInv_nn (atb : GoInterface) (P : GoString → IProp GF) :
    tokenBundleInv (GF := GF) atb P ⊢ ⌜atb ≠ GoInterface.nil⌝ := by
  unfold tokenBundleInv
  iintro ⟨%b, %rc, %h, -⟩
  ipureintro
  subst h
  simp [interface.mkOk]

/-- **The `*authClient` `api`'s structure** over the connection `conn` (`authObjAt` without the
connection's fact). -/
def authObjS (api conn : Loc) : IProp GF :=
  iprop(∃ (rac : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryAuthClient.ty) #rac :
        GoInterface) ∗
    retryAuthAt rac conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.authClient go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance authObjS_persistent (api conn : Loc) : Persistent (authObjS (GF := GF) api conn) := by
  unfold authObjS; infer_instance

theorem authObjAt_split (api : Loc) (addr : List GoString) :
    authObjAt (GF := GF) api addr ⊣⊢ ∃ conn, authObjS api conn ∗ isEtcdConn conn addr := by
  unfold authObjAt authObjS
  constructor
  · iintro ⟨%rac, %conn, %sl, #Hr, #Hra, #Hc, #Hco, #Hok⟩
    iexists conn
    iframe Hc
    iexists rac, sl
    iframe #
  · iintro ⟨%conn, ⟨%rac, %sl, #Hr, #Hra, #Hco, #Hok⟩, #Hc⟩
    iexists rac, conn, sl
    iframe #

theorem authObjAtC_of (api conn : Loc) (addr : List GoString) :
    authObjS (GF := GF) api conn ∗ isEtcdConn conn addr ⊢ authObjAtC api conn addr := by
  unfold authObjS authObjAtC
  iintro ⟨⟨%rac, %sl, #Hr, #Hra, #Hco, #Hok⟩, #Hc⟩
  iexists rac, sl
  iframe #

theorem authObjAt_of (api conn : Loc) (addr : List GoString) :
    authObjS (GF := GF) api conn ∗ isEtcdConn conn addr ⊢ authObjAt api addr := by
  iintro ⟨#Ha, #Hc⟩
  iapply (authObjAt_split api addr).2
  iexists conn
  iframe #

/-- **The `*Client` `cl`'s connection and call options** (`clientKVAt` without the connection's
fact). -/
def clientKVAtS (cl conn : Loc) : IProp GF :=
  iprop(⌜cl ≠ null⌝ ∗ ∃ sl : GoSlice,
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"conn" cl ↦□ conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"callOpts" cl ↦□ sl ∗ callOptsAt sl)

instance clientKVAtS_persistent (cl conn : Loc) : Persistent (clientKVAtS (GF := GF) cl conn) := by
  unfold clientKVAtS; infer_instance

theorem clientKVAt_of (cl conn : Loc) (addr : List GoString) :
    clientKVAtS (GF := GF) cl conn ∗ isEtcdConn conn addr ⊢ clientKVAt cl addr := by
  unfold clientKVAtS clientKVAt
  iintro ⟨⟨%Hne, %sl, #Hc, #Hco, #Hok⟩, #He⟩
  isplitr
  · ipureintro; exact Hne
  iexists conn, sl
  iframe #

/-- **The `*kv` `api`'s structure** over the connection `conn` (`kvObjAtC` without the connection's
fact). -/
def kvObjS (api conn : Loc) : IProp GF :=
  iprop(∃ (rkv : Loc) (sl : GoSlice),
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"remote" api ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryKVClient.ty) #rkv :
        GoInterface) ∗
    retryKVAt rkv conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.kv go!"callOpts" api ↦□ sl ∗ callOptsAt sl)

instance kvObjS_persistent (api conn : Loc) : Persistent (kvObjS (GF := GF) api conn) := by
  unfold kvObjS; infer_instance

theorem kvObjAtC_of (api conn : Loc) (addr : List GoString) :
    kvObjS (GF := GF) api conn ∗ isEtcdConn conn addr ⊢ kvObjAtC api conn addr := by
  unfold kvObjS kvObjAtC
  iintro ⟨⟨%rkv, %sl, #Hr, #Hrkv, #Hco, #Hok⟩, #He⟩
  iexists rkv, sl
  iframe #

theorem kvObjAt_of (api conn : Loc) (addr : List GoString) :
    kvObjS (GF := GF) api conn ∗ isEtcdConn conn addr ⊢ kvObjAt api addr := by
  iintro H
  iapply (kvObjAt_conn api addr).2
  iexists conn
  iapply kvObjAtC_of
  iexact H

/-- **The `*lessor` `l`'s structure** over the connection `conn` (`lessorAt` without the
connection's fact). -/
def lessorAtS (l conn : Loc) : IProp GF :=
  iprop(∃ (dc : GoChan) (γd : ChanNames) (sc : GoInterfaceOk)
      (scd : context.ContextDesc (IProp GF)) (lg : Loc) (d : time.Duration) (γr : GName)
      (rlc : Loc) (sl : GoSlice),
    lsF go!"donec" l ↦□ dc ∗ ownBroadcastChan dc γd (iprop(True) : IProp GF) .Unknown ∗
    lsF go!"stopCtx" l ↦□ GoInterface.ok sc ∗
    (context.isContext sc scd ∗ metadata.outgoingCtxOkC sc) ∗
    lsF go!"lg" l ↦□ lg ∗ zapLoggerOk lg ∗
    lsF go!"firstKeepAliveTimeout" l ↦□ d ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"remote" l ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.retryLeaseClient.ty) #rlc :
        GoInterface) ∗
    retryLeaseAt rlc conn ∗
    structFieldRef go_etcd_io.etcd.client.v3.lessor go!"callOpts" l ↦□ sl ∗ callOptsAt sl ∗
    (∃ γm, sync.isMutex γm (lsF go!"mu" l) (lessorInv l γr)) ∗
    sync.isOnce (lsF go!"firstKeepAliveOnce" l) (ownBroadcastChan dc γd (iprop(True) : IProp GF) .Pending)
      iprop(True))

instance lessorAtS_persistent (l conn : Loc) : Persistent (lessorAtS (GF := GF) l conn) := by
  unfold lessorAtS; infer_instance

theorem lessorAt_of (l conn : Loc) (addr : List GoString) :
    lessorAtS (GF := GF) l conn ∗ isEtcdConn conn addr ⊢ lessorAt l addr := by
  unfold lessorAtS lessorAt lessorRemoteAt
  iintro ⟨⟨%dc, %γd, %sc, %scd, %lg, %d, %γr, %rlc, %sl, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    #H9, #H10, #H11, #H12, #H13⟩, #He⟩
  iexists dc, γd, sc, scd, lg, d, γr
  iframe H1 H2 H3 H4 H5 H6 H7 H12 H13
  iexists rlc, conn, sl
  iframe #

/-- The `*lessor`'s remote over the connection it was built on (auth-lease S4, D-i). -/
theorem lessorRemoteAtC_of (l conn : Loc) (addr : List GoString) :
    lessorAtS (GF := GF) l conn ∗ isEtcdConn conn addr ⊢ lessorRemoteAtC l conn addr := by
  unfold lessorAtS lessorRemoteAtC
  iintro ⟨⟨%dc, %γd, %sc, %scd, %lg, %d, %γr, %rlc, %sl, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    #H9, #H10, #H11, #H12, #H13⟩, #He⟩
  iexists rlc, sl
  iframe #

/-- **The client `c` is ready** (persistent; see the file header): its `Auth` a `*authClient` over
its connection `conn`, and what the token fetch needs, at some `P`. -/
def clientReady (c conn : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ (api : Loc) (P : GoString → IProp GF),
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Auth" c ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #api :
        GoInterface) ∗
    authObjS api conn ∗ clientAuthAt c eps P ∗
    -- (grpc-trusted-T, T7, 2026-11-24) its connection dialed with etcd's stream interceptor
    etcdConnStream conn)

instance clientReady_persistent (c conn : Loc) (eps : List GoString) :
    Persistent (clientReady (GF := GF) c conn eps) := by
  unfold clientReady; infer_instance

/-- `clientReady` at the tokens' predicate `P` (persistent; #101 item 6). -/
def clientReadyP (c conn : Loc) (eps : List GoString) (P : GoString → IProp GF) : IProp GF :=
  iprop(∃ api : Loc,
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Auth" c ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #api :
        GoInterface) ∗
    authObjS api conn ∗ clientAuthAt c eps P)

instance clientReadyP_persistent (c conn : Loc) (eps : List GoString) (P : GoString → IProp GF) :
    Persistent (clientReadyP (GF := GF) c conn eps P) := by
  unfold clientReadyP; infer_instance

/-- **What a token fetch that must give `F` takes** (persistent; #101 item 6): the client `c` has no token, a user name and a
password, and `Authenticate` gives `F` for them (`authTokRegF`). `none`: nothing. -/
def tokFactPre (c : Loc) (eps : List GoString) (P : GoString → IProp GF) : _root_.Option (IProp GF) → IProp GF
  | none => iprop(True)
  | some F => iprop(∃ u pw : GoString,
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Username" c ↦□ u ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Password" c ↦□ pw ∗
      structFieldRef go_etcd_io.etcd.client.v3.Client go!"Token" c ↦□ ([] : GoString) ∗
      ⌜u ≠ [] ∧ pw ≠ []⌝ ∗ authTokRegF eps u pw P F)

instance tokFactPre_persistent (c : Loc) (eps : List GoString) (P : GoString → IProp GF)
    (Fo : _root_.Option (IProp GF)) : Persistent (tokFactPre c eps P Fo) := by
  cases Fo <;> unfold tokFactPre <;> infer_instance

/-- The fact asked for, if any. -/
def tokFact : _root_.Option (IProp GF) → IProp GF
  | none => iprop(True)
  | some F => iprop(□ F)

instance tokFact_persistent (Fo : _root_.Option (IProp GF)) : Persistent (tokFact Fo) := by
  cases Fo <;> unfold tokFact <;> infer_instance

/-- **What a configuration's client that must give `F` takes** (persistent; #101 item 6): `tokFactPre`'s, of `cfg`'s user name
and password. -/
def newAuthFact (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) (P : GoString → IProp GF) :
    _root_.Option (IProp GF) → IProp GF
  | none => iprop(True)
  | some F => iprop(⌜cfg.Username' ≠ [] ∧ cfg.Password' ≠ []⌝ ∗
      authTokRegF eps cfg.Username' cfg.Password' P F)

instance newAuthFact_persistent (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString)
    (P : GoString → IProp GF) (Fo : _root_.Option (IProp GF)) : Persistent (newAuthFact cfg eps P Fo) := by
  cases Fo <;> unfold newAuthFact <;> infer_instance

/-! ## The gate -/

/-- **The retry interceptor `ic` of the client `c`, once `c` is ready** (persistent).
Token refresh calls `c.Auth.Authenticate` on the client's original connection `conn`, even when
`ic` belongs to a second connection made by `Client.Dial`. The later lets us establish the
contract on the original connection itself by Löb induction (`isEtcdConn_of_ready`). -/
def etcdInterceptorOkG (c : Loc) (ic : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (eps : List GoString),
    clientReady c conn eps -∗ ▷ isEtcdConn conn eps -∗
      etcdInterceptorOk ic ∗ etcdInterceptorOkW ic ∗ etcdInterceptorOkR ic)

instance etcdInterceptorOkG_persistent (c : Loc) (ic : GoFunc) :
    Persistent (etcdInterceptorOkG (GF := GF) c ic) := by
  unfold etcdInterceptorOkG; infer_instance

open Iris.ProofMode in
/-- **The gated contracts from one over every mode** (the shape `unaryClientInterceptor`'s proof gives). -/
theorem etcdInterceptorOkG_of (c : Loc) (f : GoFunc) :
    (□ ∀ (cconn : Loc) (ceps : List GoString) (md : AttemptMode),
        clientReady c cconn ceps -∗ ▷ isEtcdConn cconn ceps -∗ etcdInterceptorOkM (GF := GF) md f) ⊢
      etcdInterceptorOkG c f := by
  iintro #Hgen
  unfold etcdInterceptorOkG
  iintro !> %cconn %ceps #Hready #Hcg
  iapply etcdInterceptorOkM_split
  iintro !> %md
  iapply Hgen $$ Hready Hcg

/- A single caller holds the retry wrapper's mutable fields across calls.
It uses one reader slot of the mutex. The stream closure can be invoked
again with the same context and options to obtain a new physical stream. -/
abbrev retryMu (s : Loc) : IProp GF :=
  sync.ownRWMutex (s.[serverStreamingRetryingStream, go!"mu"]) (fun _ => iprop(True))

def retryBuffer (s : Loc) (xs : List GoInterface) : IProp GF :=
  iprop(∃ sl : GoSlice, s.[serverStreamingRetryingStream, go!"bufferedSends"] ↦ sl ∗
    sl ↦* xs ∗ ownSliceCap (V := GoInterface) sl (DFrac.own 1))

def retryOnceAt (s : Loc) : IProp GF :=
  iprop(∃ (c o conn : Loc) (eps : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗
    s.[serverStreamingRetryingStream, go!"ctx"] ↦□ GoInterface.ok ci ∗
    s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ o ∗
    retryClientOk c ∗ clientReady c conn eps ∗ ▷ isEtcdConn conn eps ∗ ctxOk ci cd ∗ retryOptsAt o)

instance retryOnceAt_persistent (s : Loc) : Persistent (retryOnceAt (GF := GF) s) := by
  unfold retryOnceAt; infer_instance

def retryPhysical (conn : Loc) (addrs : List GoString) (om : GrpcMd)
    (Req Rep : StreamMsgT GF) (Spec : GoString → GrpcMd → StreamSpec Rep.toStreamMsg)
    (cs : GoInterface) : IProp GF :=
  iprop(∃ (l : Loc) (γ : StreamNames)
      (Dn : GoString → GrpcMd → Nat → Rep.M → IProp GF) (cd' : context.ContextDesc (IProp GF)),
    ⌜cs = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l⌝ ∗
    cliStreamIs (interface.mkOk (go.GoType.PointerType google_golang_org.grpc.clientStreamWrapper.ty) #l)
      γ Req.toStreamMsg Rep.toStreamMsg (fun _ _ => iprop(True))
      (fun a md => iprop(⌜a ∈ addrs⌝ ∗ grpcAttemptMd conn om md)) Dn cd' clientRes grpcErrShape
      cliStreamCtxTy ∗
    cliSendTok (Req := Req.toStreamMsg) γ [] ∗ cliRecvTok (Rep := Rep.toStreamMsg) γ [] ∗
    □ (∀ a md, ⌜a ∈ addrs⌝ -∗ Spec a md γ (Dn a md)))

def retryAllocated (s : Loc) (Raw : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (cs : GoInterface) (f : GoFunc) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (c co : Loc),
    retryOnceAt s ∗ retryMu s ∗ retryBuffer s [] ∗
    s.[serverStreamingRetryingStream, go!"ClientStream"] ↦ cs ∗
    s.[serverStreamingRetryingStream, go!"wasClosedSend"] ↦ false ∗
    s.[serverStreamingRetryingStream, go!"receivedGood"] ↦ false ∗
    s.[serverStreamingRetryingStream, go!"ctx"] ↦□ GoInterface.ok ci ∗ ctxOk ci cd ∗
    s.[serverStreamingRetryingStream, go!"client"] ↦□ c ∗ isClientLogger c ∗
    s.[serverStreamingRetryingStream, go!"callOpts"] ↦□ co ∗ retryOptsAt co ∗
    s.[serverStreamingRetryingStream, go!"streamerCall"] ↦□ f ∗ Raw cs ∗
    □ {{ levelTok 0 }} (App (Val #f) (Val #(GoInterface.ok ci)))
      {{ (st e : GoInterface), RET (PairV #st #e); levelTok 0 ∗
        ((⌜e = GoInterface.nil⌝ ∗ Raw st) ∨ cliOpenErr e) }})

/-- The caller supplies a reusable opening rule for the filtered options and
versioned context. It retains the descriptor facts needed by its streamer.
The direct call and each retry obtain the same physical stream predicate `Raw`. -/
def retryInterceptor (si : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (method : GoString)
      (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (desc : Loc)
      (opts : GoSlice) (vs : List GoInterface) (str : GoFunc) (Raw Start : GoInterface → IProp GF),
    {{ levelTok 0 ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗
        (∃ sd : google_golang_org.grpc.StreamDesc, desc ↦□ sd) ∗
        opts ↦*□ vs ∗ streamCallOptsOk vs ∗
        (□ ∀ (ci : GoInterfaceOk) (cd' : context.ContextDesc (IProp GF)) (om' : GrpcMd)
            (g : GoSlice) (gs : List GoInterface),
          ctxOk ci cd' -∗ metadata.outMD ci om' -∗ g ↦*□ gs -∗ streamCallOptsOk gs -∗
          □ {{ levelTok 0 }} (streamerCall str #(GoInterface.ok ci) #desc #conn #method #g)
            {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
              ((⌜err = GoInterface.nil⌝ ∗ Raw cs) ∨ (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }}) ∗
        (□ ∀ cs, Raw cs -∗ Start cs) ∗
        (□ ∀ s, retryAllocated s Raw -∗
          Start (interface.mkOk (go.GoType.PointerType serverStreamingRetryingStream.ty) #s)) }}
      (streamIcCall si #(GoInterface.ok ctx) #desc #conn #method str #opts)
    {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
        ((⌜err = GoInterface.nil⌝ ∗ Start cs) ∨ (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }})

def retryInterceptorG (c : Loc) (si : GoFunc) : IProp GF :=
  iprop(□ ∀ (conn : Loc) (eps : List GoString) (ic : GoFunc),
    ▷ clientReady c conn eps -∗ ▷ grpcConn conn eps [ic] [] clientRes -∗ ▷ etcdInterceptorOkG c ic -∗
      retryInterceptor si)

instance retryInterceptorG_persistent (c : Loc) (si : GoFunc) :
    Persistent (retryInterceptorG (GF := GF) c si) := by
  unfold retryInterceptorG; infer_instance

/-- **etcd's stream interceptor `si` of the client `c`, once `c` is ready** (persistent;
phase7-s3-interceptor, 2026-11-26): its contract (`etcdStreamIcOk`), given, a step later, that the
client is ready on a connection `conn` to `eps` (`clientReady`) whose one unary interceptor `ic` is
the client's (`etcdInterceptorOkG`): the interceptor's `getToken` makes a unary call on it. The laters
let the client's readiness, which holds the contract (`etcdConnStream`), be built by Löb induction
(`clientReady_loeb`). In addition to the direct or client-streaming contract, the
interceptor provides a retrying server stream to a caller with the replay protocol. -/
def etcdStreamIcOkG (c : Loc) (si : GoFunc) : IProp GF :=
  iprop((□ ∀ (conn : Loc) (eps : List GoString) (ic : GoFunc),
    ▷ clientReady c conn eps -∗ ▷ grpcConn conn eps [ic] [] clientRes -∗ ▷ etcdInterceptorOkG c ic -∗
      etcdStreamIcOk si) ∗ retryInterceptorG c si)

instance etcdStreamIcOkG_persistent (c : Loc) (si : GoFunc) :
    Persistent (etcdStreamIcOkG (GF := GF) c si) := by
  unfold etcdStreamIcOkG; infer_instance

/-- **The connection `conn` of the client `c` was dialed with its stream interceptor** (persistent;
phase7-s3-interceptor): `etcdConnStream`, the contract gated on the client's readiness. -/
def etcdConnStreamG (c conn : Loc) : IProp GF :=
  iprop(∃ (d : GrpcConnOpts) (si : GoFunc), grpcConnOpts conn d ∗ ⌜d.streamIc = some si⌝ ∗
    etcdStreamIcOkG c si)

instance etcdConnStreamG_persistent (c conn : Loc) : Persistent (etcdConnStreamG (GF := GF) c conn) := by
  unfold etcdConnStreamG; infer_instance

/-- **The dial's connection of the client `c`** (persistent; see the file header): `isEtcdConn`,
its interceptors' contracts gated on `clientReady`. -/
def isEtcdConnG (c conn : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ ic : GoFunc, grpcConn conn eps [ic] [] clientRes ∗ etcdInterceptorOkG c ic ∗
    -- (grpc-trusted-T, T7, 2026-11-24) dialed with etcd's stream interceptor (gated since
    -- phase7-s3-interceptor)
    etcdConnStreamG c conn)

instance isEtcdConnG_persistent (c conn : Loc) (eps : List GoString) :
    Persistent (isEtcdConnG (GF := GF) c conn eps) := by
  unfold isEtcdConnG; infer_instance

/-- A ready client can use its original dial's interceptor for a server stream. -/
theorem retryInterceptor_of_ready (c conn : Loc) (eps : List GoString) :
    isEtcdConnG (GF := GF) c conn eps ∗ clientReady c conn eps ⊢
      ∃ (ic : GoFunc) (d : GrpcConnOpts) (si : GoFunc), grpcConn conn eps [ic] [] clientRes ∗
        grpcConnOpts conn d ∗ ⌜d.streamIc = some si⌝ ∗ retryInterceptor si := by
  iintro ⟨#Hconn, #Hready⟩
  iunfold isEtcdConnG at Hconn
  icases Hconn with ⟨%ic, #Hgc, #Hic, #Hcs⟩
  iunfold etcdConnStreamG at Hcs
  icases Hcs with ⟨%d, %si, #Hco, %Hsi, #Hgate⟩
  iunfold etcdStreamIcOkG at Hgate
  icases Hgate with ⟨-, #Hgate⟩
  iunfold retryInterceptorG at Hgate
  iexists ic, d, si
  iframe Hgc Hco %Hsi
  iapply Hgate $$ %conn %eps %ic [] [] []
  · inext; iexact Hready
  · inext; iexact Hgc
  · inext; iexact Hic

/-- The connection, from its unary interceptor's gate and the client's readiness (which holds the
stream interceptor's contract, `etcdConnStream`). -/
theorem isEtcdConn_of_ready (c conn : Loc) (eps : List GoString) (ic : GoFunc) :
    grpcConn (GF := GF) conn eps [ic] [] clientRes ∗ etcdInterceptorOkG c ic ∗ clientReady c conn eps ⊢
      isEtcdConn conn eps := by
  iintro ⟨#Hg, #Hok, #Hr⟩
  iloeb as IH
  ihave #Hr' := Hr
  iunfold etcdInterceptorOkG at Hok
  ihave ⟨#H1, #H2, #H3⟩ := Hok $$ %conn %eps Hr IH
  iclear IH
  iunfold clientReady at Hr'
  icases Hr' with ⟨%_, %_, -, -, -, #Hcs⟩
  unfold isEtcdConn
  iexists ic
  iframe #

theorem isEtcdConnG_ready (c conn : Loc) (eps : List GoString) :
    isEtcdConnG (GF := GF) c conn eps ∗ clientReady c conn eps ⊢ isEtcdConn conn eps := by
  unfold isEtcdConnG
  iintro ⟨⟨%ic, #Hg, #Hok, -⟩, #Hr⟩
  iapply isEtcdConn_of_ready c conn eps ic
  iframe #

/-- A second connection made by `Client.Dial` uses the original connection `main` for
authentication. Its own resolver determines its addresses `addrs`. -/
theorem isEtcdConnG_ready_other (c main conn : Loc) (eps addrs : List GoString) :
    clientReady (GF := GF) c main eps ∗ isEtcdConnG c main eps ∗ isEtcdConnG c conn addrs ⊢
      isEtcdConn conn addrs := by
  iintro ⟨#Hr, #Hm, #Hc⟩
  ihave #Hmain : iprop(▷ isEtcdConn main eps) $$ []
  · inext
    iapply isEtcdConnG_ready c main eps
    iframe Hm Hr
  iunfold isEtcdConnG at Hm Hc
  icases Hm with ⟨%mic, #Hmg, #Hmok, -⟩
  icases Hc with ⟨%ic, #Hg, #Hok, #Hcs⟩
  iunfold etcdInterceptorOkG at Hok
  ihave ⟨#H1, #H2, #H3⟩ := Hok $$ %main %eps Hr Hmain
  iunfold etcdConnStreamG at Hcs
  icases Hcs with ⟨%d, %si, #Hco, %Hsi, #Hgate⟩
  iunfold etcdStreamIcOkG at Hgate
  icases Hgate with ⟨#Hgate, -⟩
  ihave #Hr' : iprop(▷ clientReady c main eps) $$ []
  · inext; iexact Hr
  ihave #Hmg' : iprop(▷ grpcConn (GF := GF) main eps [mic] [] clientRes) $$ []
  · inext; iexact Hmg
  ihave #Hmok' : iprop(▷ etcdInterceptorOkG (GF := GF) c mic) $$ []
  · inext; iexact Hmok
  ihave #Hs := Hgate $$ %main %eps %mic Hr' Hmg' Hmok'
  unfold isEtcdConn
  iexists ic
  iframe Hg H1 H2 H3
  unfold etcdConnStream
  iexists d, si
  iframe Hco Hs
  ipureintro; exact Hsi

/-- **The client is ready, by Löb induction** (phase7-s3-interceptor): its `Auth`, the token fetch's
facts and the dial's connection give `clientReady`, whose stream interceptor's contract the gate
(`etcdStreamIcOkG`) gives from the client's readiness a step later. -/
theorem clientReady_loeb (c conn : Loc) (eps : List GoString) (api : Loc) (P : GoString → IProp GF) :
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Auth" c ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #api :
          GoInterface) ∗
      authObjS (GF := GF) api conn ∗ clientAuthAt c eps P ∗ isEtcdConnG c conn eps ⊢
      clientReady c conn eps := by
  iintro ⟨#HA, #Ho, #Hca, #Hg⟩
  iloeb as IH
  iunfold isEtcdConnG at Hg
  icases Hg with ⟨%ic, #Hgc, #Hok, #Hcs⟩
  iunfold etcdConnStreamG at Hcs
  icases Hcs with ⟨%d, %si, #Hco, %Hsi, #Hgate⟩
  iunfold etcdStreamIcOkG at Hgate
  icases Hgate with ⟨#Hgate, -⟩
  ihave #Hgc' : iprop(▷ grpcConn (GF := GF) conn eps [ic] [] clientRes) $$ []
  · inext; iexact Hgc
  ihave #Hok' : iprop(▷ etcdInterceptorOkG (GF := GF) c ic) $$ []
  · inext; iexact Hok
  ihave #Hs := Hgate $$ %conn %eps %ic IH Hgc' Hok'
  iclear IH
  unfold clientReady
  iexists api, P
  iframe HA Ho Hca
  unfold etcdConnStream
  iexists d, si
  iframe Hco Hs
  ipureintro; exact Hsi

/-! ## The connection's tokens -/

/-- **What the per-RPC credentials of the connection `conn` returned to its attempts is none, or
the one key `token` with a token meeting `P`** (persistent; see the file header), after an update
opening the connection's invariant and a step (#81 group D, decision (A+), 2026-12-03: as
`connCredsOk`'s one-credential arm; until then a plain wand). -/
def connTokOk (conn : Loc) (P : GoString → IProp GF) : IProp GF :=
  iprop(□ ∀ cm, credsYield conn cm ={↑grpcConnN}=∗ ▷ tokMdOk P cm)

instance connTokOk_persistent (conn : Loc) (P : GoString → IProp GF) :
    Persistent (connTokOk conn P) := by
  unfold connTokOk; infer_instance

theorem connTokOk_none (conn : Loc) (Q : GrpcMd → IProp GF) (P : GoString → IProp GF) :
    connCredsOk conn [] Q ⊢ connTokOk conn P := by
  unfold connCredsOk connTokOk tokMdOk
  iintro #H
  iintro !> %cm #hy
  ihave Hc := H $$ %cm hy
  icases Hc with %hc
  subst hc
  imodintro
  inext
  isplitl []
  · ipureintro; intro k _; rfl
  · ileft; ipureintro; rfl

theorem connTokOk_one (conn : Loc) (pc : GoInterface) (P : GoString → IProp GF) :
    connCredsOk conn [pc] (tokMdOk P) ⊢ connTokOk conn P := by
  unfold connCredsOk connTokOk
  iintro #H
  iintro !> %cm #hy
  imod H $$ %cm hy with Hq
  imodintro
  inext
  icases Hq with #Hq
  iexact Hq

/-! ## The token of an attempt -/

/-- `auth.mdTokenOf` reads the keys `token` and `authorization` only. -/
theorem auth.mdTokenOf_eq (md : GrpcMd) :
    auth.mdTokenOf md =
      match mdGet md go!"token" with
      | some (v :: _) => some (strings.trimPrefix v go!"Bearer ")
      | some [] => none
      | none =>
        match mdGet md go!"authorization" with
        | some (v :: _) => some (strings.trimPrefix v go!"Bearer ")
        | _ => none := by
  cases md <;> rfl

theorem grpcReservedKey_token : ¬ grpcReservedKey go!"token" := by
  unfold grpcReservedKey; decide

theorem grpcReservedKey_authorization : ¬ grpcReservedKey go!"authorization" := by
  unfold grpcReservedKey; decide

/-- Metadata's values at a key with no empty list, from the key's value list. -/
theorem mdGet_of_vals (md : GrpcMd) (k : GoString) (h : mdGet md k ≠ some []) :
    mdGet md k = if metadata.mdVals md k = [] then none else some (metadata.mdVals md k) := by
  unfold metadata.mdVals
  unfold mdGet at h ⊢
  cases hm : md.bind (fun m => m k) with
  | none => simp
  | some vs =>
    rw [hm] at h
    cases vs with
    | nil => exact absurd rfl h
    | cons a l => simp

theorem mdGet_mdNorm (md : GrpcMd) (k : GoString) :
    mdGet (metadata.mdNorm md) k =
      if metadata.mdVals md k = [] then none else some (metadata.mdVals md k) := by
  unfold metadata.mdNorm metadata.mdVals mdGet
  cases md with
  | none => simp
  | some m =>
    simp only [Option.map_some, Option.bind_some]
    cases hm : m k with
    | none => simp
    | some vs => cases vs <;> simp

/-- The token of metadata grpc delivered (no key with no values), from its two keys' values. -/
theorem mdTokenOf_norm (md md' : GrpcMd) (hne : ∀ k, mdGet md k ≠ some [])
    (ht : metadata.mdVals md go!"token" = metadata.mdVals md' go!"token")
    (ha : metadata.mdVals md go!"authorization" = metadata.mdVals md' go!"authorization") :
    auth.mdTokenOf md = auth.mdTokenOf (metadata.mdNorm md') := by
  rw [auth.mdTokenOf_eq md, auth.mdTokenOf_eq (metadata.mdNorm md'),
    mdGet_of_vals md _ (hne _), mdGet_of_vals md _ (hne _), mdGet_mdNorm, mdGet_mdNorm, ht, ha]

/-- **Every attempt on the connection `conn` carries a token meeting `P`, or the context's own**
(persistent; the auth plan's C1, 2026-10-28; C1's review, Q1): the handler of an attempt of a call
with a context of outgoing metadata `m` (over the metadata since G2, 2026-10-30; a context's is
the `m` of `metadata.outMD ctx m`) sees a token meeting `P` (trimmed of `"Bearer "`, as the server reads it,
`auth.mdTokenOf`), or the token of the outgoing metadata as grpc delivers it
(`metadata.mdNorm`); after an update opening the connection's invariant and a step (#81 group D,
decision (A+), 2026-12-03, as `connTokOk`; until then a plain wand). For `P` timeless, as every
client's is (`auth.tokIssued`, `False`), `attemptTokOk_elim` takes the step inside the update. -/
def attemptTokOk (conn : Loc) (P : GoString → IProp GF) : IProp GF :=
  iprop(□ ∀ (m md : GrpcMd), clientAttemptMd conn m md ={↑grpcConnN}=∗
    ▷ ((∃ t, ⌜auth.mdTokenOf md = some (strings.trimPrefix t go!"Bearer ")⌝ ∗ □ P t) ∨
      ⌜auth.mdTokenOf md = auth.mdTokenOf (metadata.mdNorm m)⌝))

instance attemptTokOk_persistent (conn : Loc) (P : GoString → IProp GF) :
    Persistent (attemptTokOk conn P) := by
  unfold attemptTokOk; infer_instance

omit package_sem in
/-- **An attempt's token, at a timeless `P`, in any update containing the connection's
namespace** (#81 group D, decision (A+)): the step `attemptTokOk` takes is free there. -/
theorem attemptTokOk_elim (conn : Loc) (P : GoString → IProp GF) [hP : ∀ t, Timeless (P t)]
    (E : CoPset) (hE : (↑grpcConnN : CoPset) ⊆ E) (m md : GrpcMd) :
    attemptTokOk conn P ⊢ clientAttemptMd conn m md ={E}=∗
      ((∃ t, ⌜auth.mdTokenOf md = some (strings.trimPrefix t go!"Bearer ")⌝ ∗ □ P t) ∨
        ⌜auth.mdTokenOf md = auth.mdTokenOf (metadata.mdNorm m)⌝) := by
  iintro #H #Hmd
  unfold attemptTokOk
  iapply fupd_mask_mono hE
  imod H $$ %m %md Hmd with Hc
  imod Hc with Hc
  imodintro
  iexact Hc

/-- **The attempts' tokens from the credentials'**: grpc sends the credentials' values first. -/
theorem attemptTokOk_of (conn : Loc) (P : GoString → IProp GF) :
    connTokOk conn P ⊢ attemptTokOk conn P := by
  unfold connTokOk attemptTokOk
  iintro #H
  iintro !> %m %md #h
  iunfold clientAttemptMd at h
  iunfold streamAttemptMd at h
  icases h with ⟨%om', %hF, #h⟩
  obtain ⟨v, rfl⟩ := hF
  iunfold grpcAttemptMd at h
  icases h with ⟨%cm, #hy, %hp⟩
  obtain ⟨hvals, hne⟩ := hp
  have hot : ∀ k, k ≠ go!"client-api-version" →
      metadata.mdVals (metadata.mdSet m go!"client-api-version" [v]) k = metadata.mdVals m k := by
    intro k hk
    unfold metadata.mdVals
    rw [metadata.mdVals_mdSet_ne _ _ _ _ hk]
  have htok := hvals _ grpcReservedKey_token
  have hauth := hvals _ grpcReservedKey_authorization
  rw [hot _ (by decide)] at htok
  rw [hot _ (by decide)] at hauth
  imod H $$ %cm hy with Hq
  imodintro
  inext
  icases Hq with #Hq
  unfold tokMdOk
  icases Hq with ⟨%hoth, (%hnone | ⟨%t, %ht, #Hp⟩)⟩
  · iright
    ipureintro
    have hc0 : metadata.mdVals cm go!"token" = [] := by
      unfold metadata.mdVals; unfold mdGet at hnone; rw [hnone]; rfl
    have ha0 : metadata.mdVals cm go!"authorization" = [] := by
      have := hoth go!"authorization" (by decide)
      unfold metadata.mdVals; unfold mdGet at this; rw [this]; rfl
    apply mdTokenOf_norm md _ hne
    · rw [htok, hc0, List.nil_append]
    · rw [hauth, ha0, List.nil_append]
  · ileft
    iexists t
    iframe Hp
    ipureintro
    have hc1 : metadata.mdVals cm go!"token" = [t] := by
      unfold metadata.mdVals; unfold mdGet at ht; rw [ht]; rfl
    rw [hc1] at htok
    rw [auth.mdTokenOf_eq md, mdGet_of_vals md _ (hne _), htok]
    simp

/-! ## A quiet context's errors -/

/-- A descriptor of a quiet context (never done): any names whose closed flag is `false` for
good (as `InvServerKV`'s `todoCd`). -/
abbrev quietCd (γ : context.ContextNames) : context.ContextDesc (IProp GF) :=
  ⟨∅, none, γ, iprop(True)⟩

/-- **A quiet context's `Err()` returns client errors** (`nil`, always), at a descriptor whose
closed flag is `false` for good (as `ctxErrClient_todo`; the auth plan's C1). -/
theorem ctxErrClient_quiet (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (ci : GoInterfaceOk) (γ : context.ContextNames) :
    ctxQuiet (GF := GF) ci ∗ dghostVar γ.closedGn DFrac.discard false ⊢
      ctxErrClient ci (quietCd γ) := by
  iintro ⟨#Hq, #Hf⟩
  unfold ctxErrClient
  imodintro
  iintro %cl %Φ Hcl HΦ
  cases cl with
  | Done =>
    iunfold context.ContextClosed at Hcl
    ihave %Hag := dghostVar_agree _ _ _ _ _ $$ Hf Hcl
    simp at Hag
  | _ =>
    iunfold ctxQuiet at Hq
    icases Hq with ⟨-, #Hq, -⟩
    iapply Hq
    inext
    iapply HΦ
    · simp only [↓reduceIte]; itrivial
    · ipureintro
      exact ⟨hAs, fun ii h => by cases h⟩
    · iapply go_etcd_io.etcd.cache.v3.errCellOk_nil
    · ileft; ipureintro; rfl

/-- **A descriptor for a quiet context**, with `ctxErrClient` (the auth plan's C1: the client's
token fetch calls `Authenticate` with a quiet caller's context at it). -/
theorem quiet_ctx (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (ci : GoInterfaceOk) :
    ctxQuiet (GF := GF) ci ∗ metadata.outgoingCtxOkC ci ⊢ |==> ∃ cd : context.ContextDesc (IProp GF),
      ctxOk ci cd ∗ ctxErrClient ci cd := by
  iintro ⟨#Hq, #Ho⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γc, Hc⟩
  imod dghostVar_persist γc 1 false $$ Hc with #Hc
  imodintro
  iexists (quietCd ⟨γc, γc⟩)
  isplitl []
  · iapply ctxOk_of_quiet
    iframe Hq Ho
  iapply ctxErrClient_quiet hAs ci ⟨γc, γc⟩
  iframe #

/-! ## What `New` takes and gives -/

/-- **What `New` needs of a configuration's credentials** at the token predicate `P` (persistent;
`cfg.Token` is `""`, `clientCfgOk`): no user name or no password (no bundle, no call), or
`Authenticate` registered at the endpoints with the reply to them a token meeting `P`, the bound
on the credentials' readers (`authTokReg`, `credTokInv`), and every context's `Err()` returning
client errors (`client.ctxErrClientAll`: `Authenticate`'s `ContextError`; a top-level result
discharges it by `ctxErrClientAllW_of`; C1's review, F5), and the credentials fitting a gRPC
message (`strsSizeOk`, 2026-10-30: `Authenticate`'s request, `grpcInvokerOk`). -/
def clientAuthPre (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString)
    (P : GoString → IProp GF) : IProp GF :=
  iprop(⌜cfg.Username' = go!"" ∨ cfg.Password' = go!""⌝ ∨
    ⌜threadBound GF ≤ 2 ^ 30⌝ ∗ client.ctxErrClientAll ∗
      authTokReg eps cfg.Username' cfg.Password' P ∗ ⌜strsSizeOk [cfg.Username', cfg.Password']⌝)

instance clientAuthPre_persistent (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString)
    (P : GoString → IProp GF) : Persistent (clientAuthPre cfg eps P) := by
  unfold clientAuthPre; infer_instance

/-- An anonymous client (no user name) needs no registration. -/
theorem clientAuthPre_anon (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString)
    (P : GoString → IProp GF) (h : cfg.Username' = go!"") :
    ⊢ clientAuthPre cfg eps P := by
  unfold clientAuthPre
  ileft; ipureintro; exact Or.inl h

/-- **The client `cl`'s KV calls carry its credentials' tokens meeting `P`** (persistent; what
`New` gives at `clientAuthPre`'s `P`): its `KV` a `*kv` over a connection (`kvObjAtC`, the one
`isNewClient`'s `kvObjAt` names) whose attempts carry a token meeting `P` or the context's own
(`attemptTokOk`), and (5b) its `Auth` an `*authClient` over the same connection (`authObjAtC`), so
that an admin call's attempts are the connection's too, and (G2's F-W3, 2026-10-30) its `Watcher` a
`*watcher` whose stub is over it too (`watcherConnAt`), so that a watch's stream attempts are. -/
def clientTokAt (cl : Loc) (eps : List GoString) (P : GoString → IProp GF) : IProp GF :=
  iprop(∃ api conn : Loc,
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"KV" cl ↦□
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api : GoInterface) ∗
    kvObjAtC api conn eps ∗ attemptTokOk conn P ∗
    (∃ ap : Loc, structFieldRef go_etcd_io.etcd.client.v3.Client go!"Auth" cl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty) #ap :
          GoInterface) ∗
      authObjAtC ap conn eps) ∗
    (∃ w : Loc, structFieldRef go_etcd_io.etcd.client.v3.Client go!"Watcher" cl ↦□
        GoInterface.ok (watcherIfaceOf w) ∗ watcherConnAt w conn) ∗
    -- (S4, D-i) its `Lease`, a `*lessor` over the same connection
    ∃ lp : Loc, structFieldRef go_etcd_io.etcd.client.v3.Client go!"Lease" cl ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.lessor.ty) #lp : GoInterface) ∗
      lessorRemoteAtC lp conn eps)

instance clientTokAt_persistent (cl : Loc) (eps : List GoString) (P : GoString → IProp GF) :
    Persistent (clientTokAt cl eps P) := by
  unfold clientTokAt; infer_instance

/-- **A client's watcher's attempts carry its tokens** (G2's F-W3, 2026-10-30): the `*watcher` in
the client `cl`'s `Watcher` field, over the connection `conn` (`watcherConnAt`, from
`isClientWatcher`: `watcherConnAt_of_watcher`), is over the connection `clientTokAt` names, so the
attempts on `conn` carry a token meeting `P` or the context's own (`attemptTokOk`), what
`watchCheckOk_tok` takes. -/
theorem attemptTokOk_of_watcher (cl : Loc) (eps : List GoString) (P : GoString → IProp GF)
    (w conn : Loc) :
    structFieldRef go_etcd_io.etcd.client.v3.Client go!"Watcher" cl ↦□
        GoInterface.ok (watcherIfaceOf w) ∗ watcherConnAt w conn ∗ clientTokAt cl eps P ⊢
      attemptTokOk conn P := by
  iintro ⟨#Hw, #Hc, #Ht⟩
  iunfold clientTokAt at Ht
  icases Ht with ⟨%api, %conn', -, -, #Hk, -, ⟨%w', #Hw', #Hc'⟩, -⟩
  icombine Hw Hw' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  iunfold watcherConnAt at Hc Hc'
  icases Hc with ⟨%wc, #Hr, #Hs⟩
  icases Hc' with ⟨%wc', #Hr', #Hs'⟩
  icombine Hr Hr' gives %Heq
  simp at Heq
  obtain rfl := go.intoVal_inj Heq
  ihave %Heq := v3rpc.watchStubAt_agree wc conn conn' $$ [Hs Hs']
  · iframe #
  subst Heq
  iexact Hk

end defs

end EtcdGrove
end Perennial
