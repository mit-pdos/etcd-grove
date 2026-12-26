/-
**The client's construction** (item 5, 2026-10-17; branch `construct`): the vocabulary of
`clientv3.New` (`client/v3/client.go`), down to the dial (`grpc.NewClient`,
`Proof/google_golang_org/grpc/InvDial.lean`). Lean-first (no Rocq counterpart).

**The configuration** (`clientCfgOk cfg eps`, the premise of `New`): the endpoints `eps`, at least
one, each plain (`host:port`: no `://`, not a `unix:`/`unixs:` socket, `plainEndpoint`), the
addresses servers are served at (several since 2026-10-21, `notes/decisions.md` D27: each attempt
goes to one of them); no TLS (`TLS` nil), no token of the caller's (`Token` empty; a user name and password are any
since 2026-10-25, the auth plan's E2d: with both, `newClient` makes a token bundle, the dial passes
it to grpc as per-RPC credentials, and the token is fetched once the connection is up, `getToken`,
the client closed if that fails, `Client.Close`), no
context of the caller's (`Context` nil: the client's context is `context.TODO()`'s child), a
logger of the caller's (`Logger` non-nil: no default logger is built, `logutil`), the default call
options (`MaxCallSendMsgSize`, `MaxCallRecvMsgSize` not positive), no dial options of the caller's but
`grpc.WithNoProxy()`'s (`DialOptions` empty or only those, `noProxyOptsAt`, since 2026-11-24,
`notes/putget-dist-plan.md` §12: they set no interceptor, resolver or credentials;
`nonissues/etcd-client-dialoptions-unary-interceptor.md`, a `WithUnaryInterceptor` there would
replace the retry interceptor), no version check (`RejectOldCluster` false: `checkVersion`'s
`Status` calls) and no auto-sync (`AutoSyncInterval` zero: the `autoSync` goroutine returns at
once). `DialTimeout`, `MaxUnaryRetries`, `BackoffWaitBetween`, `BackoffJitterFraction` and
`PermitWithoutStream` are any, and so are the keepalive parameters (`DialKeepAliveTime`,
`DialKeepAliveTimeout`; since 2026-10-21, `notes/decisions.md` D28: a positive `DialKeepAliveTime`
adds grpc's keepalive option, `kaOpts`).

**The package's variables** (`clientNewVars`): `defaultCallOpts` (a full slice of grpc's scalar
call options, `callOptsAt`) and the retry defaults `defaultUnaryMaxRetries`,
`defaultBackoffWaitBetween`, `defaultBackoffJitterFraction`, never written: a premise until
package initialization (item 8) proves them part of `clientv3`'s fact.

**The resolver** (`etcdResolverOwn r eps`, exclusive; prove-grpc3, 2026-11-21: until then
axiomatized): the client's `*EtcdManualResolver` `r` (`internal/resolver`, `New` and `SetEndpoints`
translated with grpc's `resolver/manual`), not yet dialed, with the endpoints `eps`; `resolver.New`
makes it (and `etcdResolverCloser r`, what `Close` needs), `SetEndpoints` sets them (proved), and dialed with plain
endpoints it is grpc's resolver of the scheme `etcd-endpoints` to those addresses
(`etcdResolver_grpc`, `internal/resolver/ResolverAt.lean`, a theorem since #81 group D, 2026-12-03, an
axiom until then: `Build`'s initial state is `state()`'s, one `resolver.Endpoint` per endpoint at
`endpoint.Interpret(ep)`, which is `ep` for a plain endpoint; between builds the resolver is
`etcdResolverSt`).

**What `New` gives** (`isNewClient cl ep V`): the `*Client` `cl` with its connection to the server
at `ep`, the client's (`clientKVAt`: `isEtcdConn`, the retry interceptor installed), its `KV` a
`*kv` over it (`kvObjAt`, what `client_*_end_to_end` take), its `Watcher` a watcher over it
(`isClientWatcherCore`, without the watch server's facts, D19f; `isNewClient_watcher` makes it
`isClientWatcher` given the facts of the server at `ep`, `watchAddrFacts V`), its logger
and the retry interceptor's reads (`retryClientOk`); `InvClientNewResult.lean`.
-/
module

public import Proof.google_golang_org.grpc.InvDial
public import Proof.go_etcd_io.etcd.client.v3.InvRetry
public import Proof.go_etcd_io.etcd.client.v3.credentials.Defs
public import GeneratedProof.go_etcd_io.etcd.client.v3.internal.endpoint
public import GeneratedProof.go_etcd_io.etcd.client.v3.internal.resolver
public import GeneratedProof.google_golang_org.grpc.credentials
public import GeneratedProof.google_golang_org.grpc.credentials.insecure
public import GeneratedProof.google_golang_org.grpc.keepalive
public import GeneratedProof.crypto.tls
public import Spec.go_uber_org.zap.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (backoffOk)

section pure
variable [GooseExts]

/-- **A plain endpoint** (`host:port`): no `://` in it, and not a unix socket's (`unix:`,
`unixs:`); `endpoint.translateEndpoint` returns it unchanged, with `CredsOptional`. Its length is below
`2 ^ 63 - 1` (2026-12-22): `authority` calls `strings.SplitN(ep, "://", 2)`, whose `genSplit` computes
`len(s) + 1`, an `int` that overflows at `2 ^ 63 - 1`. -/
def plainEndpoint (ep : GoString) : Prop :=
  ¬ (go!"://" <:+: ep) ∧ ¬ (go!"unix:" <+: ep) ∧ ¬ (go!"unixs:" <+: ep) ∧
    ep.length < 2 ^ 63 - 1

/-- **Plain endpoints** (D27, 2026-10-21: a client of several endpoints): at least one, each
plain. -/
def plainEndpoints (eps : List GoString) : Prop :=
  eps ≠ [] ∧ ∀ ep ∈ eps, plainEndpoint ep

theorem plainEndpoints_singleton (ep : GoString) : plainEndpoint ep → plainEndpoints [ep] := by
  intro h; exact ⟨List.cons_ne_nil _ _, fun e he => by simp at he; subst he; exact h⟩

/-- The scheme of etcd's manual resolver (`internal/resolver.Schema`). -/
def etcdScheme : GoString := go!"etcd-endpoints"

end pure

section resolverOwn
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.etcd.client.v3.internal.resolver (EtcdManualResolver)
open google_golang_org.grpc.resolver.manual (Resolver)

/-- **The lock invariant of the manual resolver `mr`'s mutex** (prove-grpc3, 2026-11-21): half of its
`cc` field (the other half is the resolver's state's, `etcdResolverSt`), the field grpc's
`manual.Resolver` writes under `mu` (`Build`; grpc v1.84.0 `resolver/manual/manual.go:78-92`) and reads
(`CC`, `UpdateState`). (#81 group D, 2026-12-03) Its `lastSeenState` moved to the resolver's state:
etcd's `Build` writes it without `mu` (`InitialState`), and nothing else touches it once grpc holds
the resolver. -/
def manualResolverLockInv (mr : Loc) : IProp GF :=
  iprop(∃ cc : GoInterface, mr.[Resolver, go!"cc"] ↦{DFrac.own (Qp.half 1)} cc)

/-- **The fixed part of the manual resolver `mr`** (persistent; #81 group D, 2026-12-03): its mutex
with the lock invariant, its scheme (`etcdScheme`) and its four callbacks, read-only (never written
after `NewBuilderWithScheme`, `manual.go:30-55`: "Must not be changed after the resolver may be
built"), each a function that returns (`NewBuilderWithScheme`'s, `manual.go:36-39`, are empty). -/
def manualResolverFix (mr : Loc) : IProp GF :=
  iprop((∃ γm, sync.isMutex γm mr.[Resolver, go!"mu"] (manualResolverLockInv mr)) ∗
    mr.[Resolver, go!"scheme"] ↦□ etcdScheme ∗
    (∃ f : GoFunc, mr.[Resolver, go!"BuildCallback"] ↦□ f ∗
      □ ∀ (t : google_golang_org.grpc.resolver.Target) (c : GoInterface)
        (o : google_golang_org.grpc.resolver.BuildOptions) (Φ : val → IProp GF),
        ▷ Φ #() -∗ WP (App (App (App (Val #f) (Val #t)) (Val #c)) (Val #o)) {{ Φ }}) ∗
    (∃ f : GoFunc, mr.[Resolver, go!"UpdateStateCallback"] ↦□ f ∗
      □ ∀ (e : GoInterface) (Φ : val → IProp GF), ▷ Φ #() -∗ WP (App (Val #f) (Val #e)) {{ Φ }}) ∗
    (∃ f : GoFunc, mr.[Resolver, go!"ResolveNowCallback"] ↦□ f ∗
      □ ∀ (o : google_golang_org.grpc.resolver.ResolveNowOptions) (Φ : val → IProp GF),
        ▷ Φ #() -∗ WP (App (Val #f) (Val #o)) {{ Φ }}) ∗
    (∃ f : GoFunc, mr.[Resolver, go!"CloseCallback"] ↦□ f ∗
      □ ∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #f) (Val #())) {{ Φ }}))

instance manualResolverFix_persistent (mr : Loc) : Persistent (manualResolverFix (GF := GF) mr) := by
  unfold manualResolverFix; infer_instance

/-- **etcd's resolver `r` with the endpoints `eps`, built by grpc or not** (exclusive; #81 group D,
2026-12-03): what grpc's builder contract holds of it between builds (`grpcResolverAt`'s state, through
`etcdResolver_grpc`): half of its `Resolver` field (the other half is `etcdResolverCloser`'s), its
`endpoints` (a slice of `eps`, read-only), its `serviceConfig` (`nil`, or grpc's parse,
`grpcScOk`: `Build` sets it), the manual resolver's fixed part, half of its `cc` (any: the connection's
wrapper of the last build) and its `lastSeenState` (`Build` sets it, `InitialState`). -/
def etcdResolverSt (r : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ (mr : Loc) (sl : GoSlice) (sc : Loc) (cc : GoInterface) (ls : Loc), ⌜r ≠ null⌝ ∗
    r.[EtcdManualResolver, go!"Resolver"] ↦{DFrac.own (Qp.half 1)} mr ∗
    r.[EtcdManualResolver, go!"endpoints"] ↦ sl ∗ sl ↦*□ eps ∗
    r.[EtcdManualResolver, go!"serviceConfig"] ↦ sc ∗ grpcScOk sc ∗
    manualResolverFix mr ∗ mr.[Resolver, go!"cc"] ↦{DFrac.own (Qp.half 1)} cc ∗
    mr.[Resolver, go!"lastSeenState"] ↦ ls)

/-- **etcd's resolver `r`, not yet dialed, with the endpoints `eps`** (exclusive; prove-grpc3,
2026-11-21: until then an axiomatized predicate): the `*EtcdManualResolver` `New` builds (grpc's
`manual.Resolver` `mr` embedded, `client/v3/internal/resolver/resolver.go:31-41`): its state
(`etcdResolverSt`) with half of `mr.cc` `nil`: not yet built by grpc (`CC()` panics, which `getCC`
recovers, so `SetEndpoints` sends grpc no state). (#81 group D, 2026-12-03) Widened by what `Build`
uses: the manual resolver's callbacks and scheme (`manualResolverFix`) and its `lastSeenState`, out
of the lock invariant (etcd's `Build` writes it unlocked); its `serviceConfig` any parse (`New`'s is
`nil`). -/
def etcdResolverOwn (r : Loc) (eps : List GoString) : IProp GF :=
  iprop(∃ (mr : Loc) (sl : GoSlice) (sc : Loc) (ls : Loc), ⌜r ≠ null⌝ ∗
    r.[EtcdManualResolver, go!"Resolver"] ↦{DFrac.own (Qp.half 1)} mr ∗
    r.[EtcdManualResolver, go!"endpoints"] ↦ sl ∗ sl ↦*□ eps ∗
    r.[EtcdManualResolver, go!"serviceConfig"] ↦ sc ∗ grpcScOk sc ∗
    manualResolverFix mr ∗ mr.[Resolver, go!"cc"] ↦{DFrac.own (Qp.half 1)} GoInterface.nil ∗
    mr.[Resolver, go!"lastSeenState"] ↦ ls)

/-- An undialed resolver's state. -/
theorem etcdResolverSt_of_own (r : Loc) (eps : List GoString) :
    etcdResolverOwn (GF := GF) r eps ⊢ etcdResolverSt r eps := by
  iintro H
  iunfold etcdResolverOwn at H
  icases H with ⟨%mr, %sl, %sc, %ls, %Hr, HR, He, #Hsl, Hsc, #Hok, #Hfix, Hcc, Hls⟩
  iunfold etcdResolverSt
  iexists mr, sl, sc, GoInterface.nil, ls
  iframe HR He Hsc Hcc Hls Hsl Hok Hfix
  ipureintro; exact Hr

/-- **The right to close etcd's resolver `r`** (exclusive; prove-grpc3, 2026-11-21): the other half
of its `Resolver` field and that manual resolver's `CloseCallback`, never written after
`NewBuilderWithScheme` (grpc v1.84.0 `manual.go:53-55`: "Must not be changed after the resolver may
be built"), a function that returns (`func() {}`, `manual.go:37`). What `r.Close()` (its
`*manual.Resolver`'s, `manual.go:103-105`) needs; `New` gives it. (#81 group D, 2026-12-03) The
callback read-only: grpc's `Close` of the built resolver reads it too. -/
def etcdResolverCloser (r : Loc) : IProp GF :=
  iprop(∃ (mr : Loc) (f : GoFunc),
    r.[EtcdManualResolver, go!"Resolver"] ↦{DFrac.own (Qp.half 1)} mr ∗
    mr.[Resolver, go!"CloseCallback"] ↦□ f ∗
    □ (∀ Φ : val → IProp GF, ▷ Φ #() -∗ WP (App (Val #f) (Val #())) {{ Φ }}))

end resolverOwn

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The resolver `r` as grpc's `resolver.Builder`. -/
abbrev resolverIface (r : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.internal.resolver.EtcdManualResolver.ty)
    #r

/-- A field of a `*Client`. -/
abbrev clientF (cl : Loc) (f : GoString) : Loc :=
  structFieldRef go_etcd_io.etcd.client.v3.Client f cl

end addrs

section dials
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Every connection the client `cl` dials uses no proxy and no TLS** (persistent; #102, 2026-12-25): `clientDirect` of its
configuration's options and its endpoints, its `creds` nil and its endpoints plain (`https://` and `unixs:` ones use TLS), all read-only. `Client.Dial` (`Maintenance`'s calls) makes a new connection to the
endpoint it is given with the same options and a target that carries the client's first endpoint (`Client.dial`). -/
def clientDialsDirect (cl : Loc) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.client.v3.Config) (esl : GoSlice) (eps : List GoString) (n : Nat),
    clientF cl go!"cfg" ↦□ cfg ∗ noProxyOptsAt cfg.DialOptions' n ∗
    clientF cl go!"endpoints" ↦□ esl ∗ esl ↦*□ eps ∗
    clientF cl go!"creds" ↦□ GoInterface.nil ∗ ⌜plainEndpoints eps⌝ ∗
    ⌜0 < n ∨ (∃ ep, eps.head? = some ep ∧ netAddrLit ep = true) ∨ http.NoProxyEnv (hG := hG)⌝)

instance clientDialsDirect_persistent (cl : Loc) : Persistent (clientDialsDirect (GF := GF) cl) := by
  unfold clientDialsDirect; infer_instance

end dials

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The package variables `New` reads** (persistent; see the file header). -/
def clientNewVars : IProp GF :=
  iprop((∃ sl : GoSlice,
      globalAddr go_etcd_io.etcd.client.v3.defaultCallOpts ↦□ sl ∗ callOptsAt sl) ∗
    (∃ n : w64, globalAddr go_etcd_io.etcd.client.v3.defaultUnaryMaxRetries ↦□ n) ∗
    (∃ d : time.Duration, globalAddr go_etcd_io.etcd.client.v3.defaultBackoffWaitBetween ↦□ d) ∗
    (∃ f : w64, globalAddr go_etcd_io.etcd.client.v3.defaultBackoffJitterFraction ↦□ f))

instance clientNewVars_persistent : Persistent (clientNewVars (GF := GF)) := by
  unfold clientNewVars; infer_instance

/-- Options holding only scalars are call options the client passes. -/
theorem callOptsOk_scalar (vs : List GoInterface) :
    ⌜∀ v ∈ vs, ∃ (t : go.GoType) (x : val), v = interface.mkOk t x ∧ t ∈ grpcScalarOptTys⌝ ⊢
      callOptsOk (GF := GF) vs := by
  induction vs with
  | nil => iintro -; unfold callOptsOk; iapply BigSepL.bigSepL_nil.2; itrivial
  | cons v vs ih =>
    iintro %h
    unfold callOptsOk
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · unfold callOptOk; ileft; ipureintro; exact h v List.mem_cons_self
    · have ih' := ih; unfold callOptsOk at ih'
      iapply ih'; ipureintro; exact fun w hw => h w (List.mem_cons_of_mem _ hw)

/-- Snapshot calls use the retry limit set by the client package initializer. -/
theorem streamMaxRetries_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ⊢
      ∃ n : w64, globalAddr go_etcd_io.etcd.client.v3.defaultStreamMaxRetries ↦□ n := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, -, ⟨-, $⟩, -⟩

/-- **`clientNewVars` is part of `client/v3`'s package facts** (`clientv3Init`; item 8, 2026-10-17:
until then a premise of `New` and its callees). -/
theorem clientNewVars_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ⊢ clientNewVars := by
  iintro #Hp
  ihave Hi : (go_etcd_io.etcd.cache.v3.clientv3Init : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  icases Hi with ⟨-, -, ⟨%sl, %vs, #Hsl, #Hvs, %Hv⟩, ⟨#Hn, -⟩, #Hd, #Hf, -⟩
  unfold clientNewVars
  iframe #
  unfold callOptsAt
  iexists vs
  iframe Hvs
  isplitr
  · ipureintro; exact Hv.1
  isplitl
  · iapply callOptsOk_scalar
    ipureintro
    exact Hv.2
  ipureintro
  exact Hv.2

/-- **What the client's API constructors read of a `*Client`** (persistent; `NewCluster`,
`NewLease`, `NewAuth`, `NewMaintenance`): non-nil, its logger, its connection, call options and
configuration, read-only; (#102, 2026-12-25) and grpc's `EnableTracing` `false` for good (`tracingOff`: `NewMaintenance`'s
dials). -/
def clientCoreAt (c : Loc) : IProp GF :=
  iprop(⌜c ≠ null⌝ ∗ isClientLogger c ∗ (∃ conn : Loc, clientF c go!"conn" ↦□ conn) ∗
    (∃ sl : GoSlice, clientF c go!"callOpts" ↦□ sl) ∗
    (∃ cfg : go_etcd_io.etcd.client.v3.Config, clientF c go!"cfg" ↦□ cfg) ∗ tracingOff)

instance clientCoreAt_persistent (c : Loc) : Persistent (clientCoreAt (GF := GF) c) := by
  unfold clientCoreAt; infer_instance

/-- **The keepalive option of a configuration's dial** (D28): grpc's `WithKeepaliveParams` when
`DialKeepAliveTime` is positive (`dialSetupOpts`), none otherwise. -/
def kaOpts (cfg : go_etcd_io.etcd.client.v3.Config) : List GrpcDialOpt :=
  if 0 < sint.Z cfg.DialKeepAliveTime' then [.keepalive] else []

/-- The keepalive option sets no unary interceptor. -/
theorem unaryIcsOf_kaOpts (cfg : go_etcd_io.etcd.client.v3.Config) (ds : List GrpcDialOpt) :
    unaryIcsOf (kaOpts cfg ++ ds) = unaryIcsOf ds := by
  unfold kaOpts
  split
  · exact unaryIcsOf_keepalive ds
  · rfl

/-- The keepalive option keeps a dial `NewClient`'s. -/
theorem dialOk_kaOpts (cfg : go_etcd_io.etcd.client.v3.Config) (ds : List GrpcDialOpt)
    (rb : GoInterface) : dialOk ds rb → dialOk (kaOpts cfg ++ ds) rb := by
  unfold kaOpts
  split
  · exact dialOk_keepalive ds rb
  · exact id

/-- **A client with `n` `WithNoProxy()` options and the endpoints `eps` dials with no proxy** (persistent; #102,
2026-12-25, `grpcDialDirect` of its dial): it has at least one such option, or its first endpoint, which the target
of `Client.dial` carries (`etcd-endpoints://0x<n>/<first endpoint>`) and from which grpc-go decides for all of them,
is a numeric loopback literal, or no proxy variable is set in the environment the process starts with. -/
def clientDirect (n : Nat) (eps : List GoString) : IProp GF :=
  iprop(⌜0 < n⌝ ∨ ⌜∃ ep, eps.head? = some ep ∧ netAddrLit ep = true⌝ ∨ http.noProxyEnv (hG := hG))

instance clientDirect_persistent (n : Nat) (eps : List GoString) :
    Persistent (clientDirect (GF := GF) n eps) := by
  unfold clientDirect; infer_instance

/-- `clientDirect` is pure. -/
theorem clientDirect_pure (n : Nat) (eps : List GoString) : clientDirect (GF := GF) n eps ⊢
    ⌜0 < n ∨ (∃ ep, eps.head? = some ep ∧ netAddrLit ep = true) ∨ http.NoProxyEnv (hG := hG)⌝ := by
  unfold clientDirect
  iintro (%h | %h | H)
  · ipureintro; exact .inl h
  · ipureintro; exact .inr (.inl h)
  · ihave %h := http.noProxyEnv_pure $$ H
    ipureintro; exact .inr (.inr h)

/-- One `WithNoProxy()` is enough. -/
theorem clientDirect_noProxy (n : Nat) (eps : List GoString) : ⊢ clientDirect (GF := GF) (n + 1) eps := by
  unfold clientDirect; ileft; ipureintro; omega

/-- A loopback first endpoint is enough. -/
theorem clientDirect_lit (n : Nat) (ep : GoString) (eps : List GoString) (h : netAddrLit ep = true) :
    ⊢ clientDirect (GF := GF) n (ep :: eps) := by
  unfold clientDirect; iright; ileft; ipureintro; exact ⟨ep, rfl, h⟩

/-- **`New`'s configuration premise** (persistent; see the file header): the configuration `cfg`
of one plain endpoint `ep`. (Sweep repairs 1, R1-2: its logger a zap logger, `zapLoggerOk`; until
then `cfg.Logger' ≠ null`, which a zero `&zap.Logger{}` meets.) (#102, 2026-12-25: and no proxy,
`clientDirect`; and grpc's `EnableTracing` is `false` for good, `tracingOff`, for the dial.) -/
def clientCfgOk (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) : IProp GF :=
  iprop(cfg.Endpoints' ↦*□ eps ∗ (∃ n : Nat, noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n eps) ∗
    ⌜plainEndpoints eps ∧ cfg.TLS' = null ∧
      cfg.Token' = [] ∧ cfg.Context' = GoInterface.nil ∧
      sint.Z cfg.MaxCallSendMsgSize' ≤ 0 ∧ sint.Z cfg.MaxCallRecvMsgSize' ≤ 0 ∧
      cfg.RejectOldCluster' = false ∧
      cfg.AutoSyncInterval' = W64 0⌝ ∗
    zapLoggerOk cfg.Logger' ∗ tracingOff)

instance clientCfgOk_persistent (cfg : go_etcd_io.etcd.client.v3.Config) (eps : List GoString) :
    Persistent (clientCfgOk (GF := GF) cfg eps) := by
  unfold clientCfgOk; infer_instance

/-- **The client `cl` dials with no proxy** (persistent; 2026-11-24, `notes/putget-dist-plan.md` §12,
finding F1): its configuration (the `cfg` field, read-only: `New`'s argument) carries one
`grpc.WithNoProxy()` option or more and no other dial option, which `dial` appends to the client's
dial (`dialWithBalancer`, the one dial `New` makes). So the client's connection dials its endpoints
themselves: grpc-go never sends its calls through an HTTP `CONNECT` proxy that the process
environment names (`HTTPS_PROXY`). What the cross-machine axioms of `examples/etcd/dist` take of a
client. -/
def clientNoProxy (cl : Loc) : IProp GF :=
  iprop(∃ (cfg : go_etcd_io.etcd.client.v3.Config) (n : Nat), ⌜0 < n⌝ ∗
    clientF cl go!"cfg" ↦□ cfg ∗ noProxyOptsAt cfg.DialOptions' n)

instance clientNoProxy_persistent (cl : Loc) : Persistent (clientNoProxy (GF := GF) cl) := by
  unfold clientNoProxy; infer_instance

end defs

end EtcdGrove
end Perennial
