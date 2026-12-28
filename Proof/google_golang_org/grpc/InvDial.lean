/-
**grpc's dial: the client side's producer** (item 5, client construction, 2026-10-17; branch
`construct`). Lean-first (no Rocq counterpart). Until now nothing produced the client's connection
`grpcConn conn addr ics dopts` (`InvGrpc.lean`): `client_*_end_to_end` took it as a premise. Here,
grpc's `NewClient` produces it, from what the dial options set (the axioms of the option
constructors, `Spec/google_golang_org/grpc/With*.lean`, and of `NewClient`,
`Spec/google_golang_org/grpc/NewClient.lean`).

**Dial options** (`GrpcDialOpt`, `grpcDialOptIs o d`): a `grpc.DialOption` is opaque (grpc's
`funcDialOption`, a closure over grpc's `dialOptions`); `grpcDialOptIs o d` says that the option `o`
does `d` to the dial's options. The descriptors are those `clientv3.New` passes (its `dialSetupOpts`
and `dialWithBalancer`); an option only an axiom of its constructor introduces, so every option a
proof holds a descriptor of is one of these:
* `.unaryInterceptor ic` (`WithUnaryInterceptor(ic)`: sets `dopts.unaryInt`; the last one wins);
* `.streamInterceptor ic` (`WithStreamInterceptor(ic)`: sets `dopts.streamInt`; the last wins);
* `.transportCreds c` (`WithTransportCredentials(c)`: sets `dopts.copts.TransportCredentials` to `c`;
  since 2026-12-02 it names `c`, of any value, nil included: `NewClient` dials only with insecure
  ones, `dialCredsInsecure`, see below);
* `.resolvers rbs` (`WithResolvers(rbs...)`: appends to `dopts.resolvers`, the builders `NewClient`
  looks the target's scheme up in before grpc's global registry);
* `.keepalive` (`WithKeepaliveParams(kp)`: sets `dopts.copts.KeepaliveParams`, since 2026-10-21,
  `notes/decisions.md` D28): it sets no interceptor and no resolver; at run time the transport
  pings and closes the connection when a ping goes unanswered, which fails the calls on it, as
  `ClientConn.Invoke`'s and `NewStream`'s axioms already allow;
* `.perRPCCreds c` (`WithPerRPCCredentials(c)`: appends to `dopts.copts.PerRPCCredentials`, since
  2026-10-25, the auth plan's E2d: a client with a user name): it sets no interceptor and no
  resolver; at run time each attempt's outgoing metadata gains what the credentials'
  `GetRequestMetadata` returns (etcd's: its token, if any), and an error of theirs fails the
  attempt, which the attempt contract (`grpcInvokerOk`) already allows; what the credentials
  return to the attempts is `connCredsOk` (`NewClient`'s post, since the auth plan's C1);
* `.noProxy` (`WithNoProxy()`: sets `dopts.useProxy` to `false`, since 2026-11-24,
  `notes/putget-dist-plan.md` §12, finding F1; etcdstart's `NewClients` passes it): it sets no
  interceptor, no resolver and no credentials; at run time the connection dials each resolved
  address itself, never through an HTTP `CONNECT` proxy named by the process environment
  (`HTTPS_PROXY` or `https_proxy`), which grpc-go's delegating resolver reads otherwise. The model (`models/grpc`) reads no
  proxy variable; `NewClient` takes one of the three facts that exclude a proxy (`grpcDialDirect`; #102,
  2026-12-25; until then it took none and said the same of a dial with or without this option).
* `.insecure` (`WithInsecure()`: sets `dopts.copts.TransportCredentials` to grpc's insecure credentials,
  a value of type `insecureTC`, as `insecure.NewCredentials()` returns, `insecureCredsIs`; since
  2026-12-01, quepaxa's dial):
  it says which, as `.transportCreds c` with `insecureCredsIs c` does: non-nil, whose `Info()` is
  `{SecurityProtocol: "insecure"}`;
* `.defaultScheme s` (`withDefaultScheme(s)`, unexported: `DialContext` prepends
  `withDefaultScheme("passthrough")`; sets `dopts.defaultScheme`, the scheme `NewClient` falls back to
  for a target with no registered scheme);
* `.localDNS` (`WithLocalDNSResolution()`: sets `dopts.enableLocalDNSResolution`, which only grpc-go's
  proxy resolver reads, for a `dns` target; `DialContext` prepends it).
An option a descriptor does not describe (`WithChainUnaryInterceptor`, `WithDefaultCallOptions`,
...) has no descriptor: a dial that holds one is not covered
(`clientv3.New`'s premises exclude `Config.DialOptions`,
`nonissues/etcd-client-dialoptions-unary-interceptor.md`).
A future descriptor or spec for `WithStatsHandler`, `WithDefaultCallOptions`, `ForceCodec` or a global
dial-option hook (`internal.AddGlobalDialOptions`) must exclude the replies a registration gives
`recvOwn` (QuePaxa's `RecorderResponse`, `pbRecorderResponseT_repReg`): their ownership after `Invoke`
returns holds only while grpc keeps no reference to the reply, which a stats handler or another codec
breaks (the review of that registration, caveat 1; `notes/quepaxa-plain-plan.md` §8, option (b)).

**The transport credentials** (`dialCredsInsecure ds`, since 2026-12-02): `NewClient` dials only with
grpc's insecure transport credentials, those of the last option setting them (`.insecure`, or
`.transportCreds c` with `insecureCredsIs c`; grpc applies the options in order, each closure
overwriting `copts.TransportCredentials`), or none (`NewClient` then fails,
`errNoTransportSecurity`). `ClientConn.Invoke`'s axiom says which peer grpc writes (`grpcWrotePeer`:
no `AuthInfo` or insecure's, a `*net.TCPAddr`), which holds only of those credentials: other ones'
`ClientHandshake` chooses the `AuthInfo` and may wrap the connection (until then
`.transportCreds` named no credentials, and a dial with any was covered: the soundness gap of
`notes/axiom-review/grpc-creds-peer.md`).

**The unary chain** (`unaryIcsOf ds`): grpc's `chainUnaryClientInterceptors` runs `dopts.unaryInt`
(the last `WithUnaryInterceptor`'s) first, then `dopts.chainUnaryInts`, which no descriptor sets:
the chain is the last `.unaryInterceptor`'s, or empty. No descriptor sets default call options
(`WithDefaultCallOptions`): they are `[]`.

**The stream interceptor** (phase7-s3-interceptor, 2026-11-26): `NewClient` gives the connection's
options (`grpcConnOpts conn (connOptsOf ds)`), whose stream interceptor (`streamIcOf ds`) grpc's
`ClientConn.NewStream` calls with grpc's streamer (`grpcStreamerOk`, `InvGrpcStreamer.lean`); what
the interceptor does is its own contract (etcd's: `streamIcOk … etcdVersionMd`, proved). Until then
the axiomatized property `streamIcMdIs si F` (grpc-trusted-T, T7) and `streamMdOk`; until T7
`NewClient` required the dial's stream interceptor to be etcd's (`etcdStreamInterceptor`).

**The passthrough resolver** (`dialPassthrough`, T7): a dial to `passthrough:///a` with no resolver
option reaches the one address `a`.

**The resolver** (`grpcResolverAt rb scheme addrs`, exclusive; a definition since #81 group D,
2026-12-03, the contract below the file's definitions, axiomatized until then): the resolver builder
`rb` (a `resolver.Builder`), for the scheme `scheme`, resolves to the addresses `addrs`, for good
(a list since 2026-10-21, `notes/decisions.md` D27; one address until then):
the resolver's state is grpc's once it is dialed with (`NewClient` takes it), and its service
config sets no method config: no retry policy, no `timeout`, no `waitForReady` (k8s 7e-1, 2026-11-10, decided by etcd-grove-81: a `retryPolicy` that
exhausts its attempts makes grpc-go v1.84 return a `*fmt.wrapError`, `stream.go:867`, which
`grpcInvokerOk`/`cliStreamErr` exclude through `clientErr`; no dial option of `GrpcDialOpt` sets a
default service config). etcd's `EtcdManualResolver` gives it for plain endpoints
(`client/v3/InvNew.lean`, `etcdResolver_grpc`: `{"loadBalancingPolicy":"round_robin"}` only).
-/
module

public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.net.http.ProxyEnv
public import Proof.net.InvNet
public import Perennial.Proof.sync.RWMutexGuard
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts]

/-- **What a dial option does** (see the file header). -/
inductive GrpcDialOpt where
  | unaryInterceptor (ic : GoFunc)
  | streamInterceptor (ic : GoFunc)
  | transportCreds (c : GoInterface)
  | resolvers (rbs : List GoInterface)
  | keepalive
  | perRPCCreds (pc : GoInterface)
  | noProxy
  | insecure
  | defaultScheme (s : GoString)
  | localDNS

/-- The per-RPC credentials a descriptor adds, if it adds some. -/
def GrpcDialOpt.credsOf : GrpcDialOpt → Option GoInterface
  | .perRPCCreds pc => some pc
  | _ => none

/-- **The per-RPC credentials of a dial with the options `ds`**, in order (grpc appends each
`WithPerRPCCredentials`'s to `dopts.copts.PerRPCCredentials`). -/
def credsOfDial (ds : List GrpcDialOpt) : List GoInterface := ds.filterMap GrpcDialOpt.credsOf

@[simp] theorem credsOfDial_nil : credsOfDial [] = [] := rfl

@[simp] theorem credsOfDial_cons (d : GrpcDialOpt) (ds : List GrpcDialOpt) :
    credsOfDial (d :: ds) = (d.credsOf.toList ++ credsOfDial ds) := by
  unfold credsOfDial; cases h : d.credsOf <;> simp [List.filterMap_cons, h]

theorem credsOfDial_append (ds ds' : List GrpcDialOpt) :
    credsOfDial (ds ++ ds') = credsOfDial ds ++ credsOfDial ds' := by
  unfold credsOfDial; exact List.filterMap_append

/-- The unary interceptor a descriptor sets, if it sets one. -/
def GrpcDialOpt.unaryOf : GrpcDialOpt → Option GoFunc
  | .unaryInterceptor ic => some ic
  | _ => none

/-- **The unary interceptor chain of a dial with the options `ds`** (see the file header): the
last `WithUnaryInterceptor`'s, or none. -/
def unaryIcsOf (ds : List GrpcDialOpt) : List GoFunc :=
  match (ds.filterMap GrpcDialOpt.unaryOf).getLast? with
  | some ic => [ic]
  | none => []

/-- Keepalive sets no unary interceptor. -/
theorem unaryIcsOf_keepalive (ds : List GrpcDialOpt) :
    unaryIcsOf (.keepalive :: ds) = unaryIcsOf ds := by
  unfold unaryIcsOf
  simp [List.filterMap_cons, GrpcDialOpt.unaryOf]

/-- No-proxy options set no unary interceptor. -/
theorem unaryIcsOf_noProxy (ds : List GrpcDialOpt) (n : Nat) :
    unaryIcsOf (ds ++ List.replicate n .noProxy) = unaryIcsOf ds := by
  unfold unaryIcsOf
  have h : (List.replicate n GrpcDialOpt.noProxy).filterMap GrpcDialOpt.unaryOf = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, List.filterMap_cons, GrpcDialOpt.unaryOf, ih]
  simp [List.filterMap_append, h]

/-- No-proxy options add no per-RPC credentials. -/
theorem credsOfDial_noProxy (n : Nat) : credsOfDial (List.replicate n .noProxy) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, GrpcDialOpt.credsOf, ih]

/-- Per-RPC credentials set no unary interceptor. -/
theorem unaryIcsOf_perRPCCreds (ds : List GrpcDialOpt) (pc : GoInterface) :
    unaryIcsOf (ds ++ [.perRPCCreds pc]) = unaryIcsOf ds := by
  unfold unaryIcsOf
  simp [List.filterMap_append, GrpcDialOpt.unaryOf]

end defs

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open google_golang_org.grpc.resolver (Address Endpoint State Target BuildOptions ResolveNowOptions)

/-! ## The resolver contract (#81 group D, 2026-12-03: `grpcResolverAt` defined; until then an
axiomatized predicate) -/

/-- **The service configurations a resolver may ask grpc to parse** (pure): round robin's (etcd's
`{"loadBalancingPolicy": "round_robin"}`, or the same without the space) and the empty one. The
model's `parseServiceConfig` (`models/grpc/service_config.go:137`) compacts the JSON's white space and
accepts exactly these two compacted forms (anything else is `stuck()`, not modelled). -/
def grpcScJsonOk (js : GoString) : Prop :=
  js = go!"{\"loadBalancingPolicy\": \"round_robin\"}" ∨
    js = go!"{\"loadBalancingPolicy\":\"round_robin\"}" ∨ js = go!"{}"

/-- **A service config grpc parsed, or none** (persistent): `nil`, or a read-only
`serviceconfig.ParseResult` with no error whose config is a read-only `*ServiceConfig` of the shape
the model's `parseServiceConfig` builds (`&ServiceConfig{rawJSONString: js}`,
`models/grpc/service_config.go:142`) of a JSON `js` it accepts (`grpcScJsonOk`): exactly what the
model's `ccResolverWrapper.ParseServiceConfig` returns. `rawJSONString` is unexported and the model's
parse is the only code that sets it, so only a parse by grpc gives this (#81 group D, r9's review,
2026-12-03: until then any `*ServiceConfig` was admitted, and a user-built `&grpc.ServiceConfig{}`
crashes grpc-go v1.84.0's balancer, `gracefulswitch.ChildName`, while a user-built `Methods` entry
would set a method config grpc-go applies). The model's `UpdateState` only checks a config's type
(`stuck()` on an error or another type, `model_clientconn.go:105-112`) and applies none (`cc.sc` stays
`nil`), so no method config, retry policy, timeout or `waitForReady` reaches a call. -/
def grpcScOk (p : Loc) : IProp GF :=
  iprop(⌜p = null⌝ ∨ ∃ (sc : Loc) (js : GoString),
    p ↦□ ({ Config' := interface.mkOk (go.GoType.PointerType google_golang_org.grpc.ServiceConfig.ty) #sc,
            Err' := GoInterface.nil } : google_golang_org.grpc.serviceconfig.ParseResult) ∗
    sc ↦□ ({ (zeroValDef : google_golang_org.grpc.ServiceConfig) with rawJSONString' := js }) ∗
    ⌜grpcScJsonOk js⌝)

instance grpcScOk_persistent (p : Loc) : Persistent (grpcScOk (GF := GF) p) := by
  unfold grpcScOk; infer_instance

/-- **An address among `addrs`** (pure): its `Addr` is one of them, and it carries no attributes and
no `Metadata` (etcd's and the passthrough resolver's addresses set only `Addr` and `ServerName`). The
`Metadata` (an `any`) is `nil` since r9's review (2026-12-03): the model's `ccResolverWrapper.update`
dedups addresses with `Address.Equal`, which compares `Metadata` with `==` and panics on an
uncomparable dynamic type (`models/grpc/model_clientconn.go:82-88`, `resolver/resolver.go:130-135`). -/
def grpcAddrIn (addrs : List GoString) (a : Address) : Prop :=
  a.Addr' ∈ addrs ∧ a.Attributes' = null ∧ a.BalancerAttributes' = null ∧ a.Metadata' = GoInterface.nil

/-- **A resolver state whose addresses are among `addrs`** (persistent): its `Addresses`, and the
`Addresses` of each of its `Endpoints`, read-only, each among `addrs` (`grpcAddrIn`), and its service
config grpc's parse (`grpcScOk`). -/
def grpcStateOk (addrs : List GoString) (st : State) : IProp GF :=
  iprop(∃ (ads : List Address) (es : List Endpoint),
    st.Addresses' ↦*□ ads ∗ ⌜∀ a ∈ ads, grpcAddrIn addrs a⌝ ∗ st.Endpoints' ↦*□ es ∗
    ([∗list] e ∈ es, ∃ ads' : List Address, e.Addresses' ↦*□ ads' ∗ ⌜∀ a ∈ ads', grpcAddrIn addrs a⌝) ∗
    grpcScOk st.ServiceConfig')

instance grpcStateOk_persistent (addrs : List GoString) (st : State) :
    Persistent (grpcStateOk (GF := GF) addrs st) := by
  unfold grpcStateOk; infer_instance

/-- **What grpc's `resolver.ClientConn` `ccv` (the connection's resolver wrapper) does for the resolver
it builds** (persistent): `UpdateState(st)` of a state of addresses among `addrs` returns (any error),
and `ParseServiceConfig(js)` of a config `grpcScJsonOk` returns a parse `grpcScOk` (non-nil). These are
the wrapper's methods the resolvers of the dials grpc proves (etcd's `EtcdManualResolver`, through its
manual resolver, and the passthrough resolver) call; they may call them from any goroutine.
(#94 dyn, 2026-12-15) `ccv` is a `*ccResolverWrapper`, the one grpc makes for the build: the model's
`exitIdleMode` passes `ccr := newCCResolverWrapper(cc)` (`models/grpc/model_clientconn.go:216,231`),
as grpc-go v1.84.0 does on a dial with a custom dialer or without a proxy (`resolver_wrapper.go:89-90`,
`ccr.resolver, err = ccr.cc.resolverBuilder.Build(ccr.cc.parsedTarget, ccr, opts)`, `ccr` a
`*ccResolverWrapper`; etcd's client dials with `WithContextDialer`; otherwise grpc-go builds through
`delegatingresolver.New`, `:92`, whose wrapper the model does not have); so its `UpdateState` and
`ParseServiceConfig` are the model's translated methods (`model_clientconn.go:150,183`), not whatever an
instance's method table holds. -/
def grpcResolverCCOk (ccv : GoInterface) (addrs : List GoString) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜ccv = GoInterface.ok ii⌝ ∗
    ⌜ii.ty = go.GoType.PointerType google_golang_org.grpc.ccResolverWrapper.ty⌝ ∗
    (□ ∀ st : State, {{ grpcStateOk addrs st }}
      (App (Val #(methods ii.ty go!"UpdateState" ii.v)) (Val #st))
    {{ (err : GoInterface), RET #err; True }}) ∗
    (□ ∀ js : GoString, {{ ⌜grpcScJsonOk js⌝ }}
      (App (Val #(methods ii.ty go!"ParseServiceConfig" ii.v)) (Val #js))
    {{ (p : Loc), RET #p; ⌜p ≠ null⌝ ∗ grpcScOk p }}))

instance grpcResolverCCOk_persistent (ccv : GoInterface) (addrs : List GoString) :
    Persistent (grpcResolverCCOk (GF := GF) ccv addrs) := by
  unfold grpcResolverCCOk; infer_instance

/-- **A built resolver `res`, whose builder's state `S` it gives back when closed**: `ResolveNow(o)`
returns, any number of times (grpc calls it under the connection's `idleMu`, while the resolver is
not closed), and `Close()` (once: grpc closes a resolver once, entering idleness or closing the
connection) returns with `S`. -/
def grpcResolverBuilt (res : GoInterface) (S : IProp GF) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜res = GoInterface.ok ii⌝ ∗
    (□ ∀ o : ResolveNowOptions, {{ True }}
      (App (Val #(methods ii.ty go!"ResolveNow" ii.v)) (Val #o))
    {{ RET #(); True }}) ∗
    ∀ Φ : val → IProp GF, ▷ (S -∗ Φ #()) -∗
      WP (App (Val #(methods ii.ty go!"Close" ii.v)) (Val #())) {{ Φ }})

/-- **A URL scheme as grpc looks it up** (pure; r9's review, 2026-12-03): a non-empty RFC 3986
scheme in lower case: a letter, then letters, digits, `+`, `-` or `.`, all lower case. `NewClient`
parses its target with `url.Parse`, which takes the scheme only of this shape (`getScheme`) and lowers
its case, then compares it with each dial resolver's `Scheme()` exactly (`getResolver`,
`models/grpc/clientconn.go:670-677`, as grpc-go v1.84.0): a builder whose `Scheme()` has an upper-case
letter (or another character) is never chosen for a target it prefixes, and grpc falls back to the
default scheme's resolver instead. -/
def grpcSchemeOk (s : GoString) : Prop :=
  s ≠ [] ∧ (∀ c ∈ s.take 1, 97#8 ≤ c ∧ c ≤ 122#8) ∧
    ∀ c ∈ s, (97#8 ≤ c ∧ c ≤ 122#8) ∨ (48#8 ≤ c ∧ c ≤ 57#8) ∨ c = 43#8 ∨ c = 45#8 ∨ c = 46#8

/-- **The resolver builder `rb` resolves the scheme `scheme` to the addresses `addrs`, for good**
(exclusive; #81 group D, 2026-12-03: a definition, the contract grpc's dial needs of a resolver
builder; until then an axiomatized predicate): for some state `S` of the builder's, held:
* `rb` is not an `AuthorityOverrider` (`NewClient`'s `initAuthority` asks it for the authority
  otherwise: the type assertion fails);
* `rb.Scheme()` returns `scheme` (given `S`, given back), a lower-case scheme (`grpcSchemeOk`, since
  r9's review): `NewClient` looks the target's scheme, as `url.Parse` gives it, up in the dial's
  resolvers by it;
* `rb.Build(target, ccv, opts)`, given `S` and a resolver wrapper `ccv` that accepts states of
  addresses among `addrs` (`grpcResolverCCOk`), does not fail: it returns no error and a built resolver
  that gives `S` back when closed (`grpcResolverBuilt`). (2026-12-22, a soundness fix,
  `notes/axiom-review/resolver-build-error.md`: until then it could also return any error whose `Error()`
  returns. grpc-go v1.84.0 fails the RPCs with a failed `Build`'s error as it is, `status.Error(Unavailable,
  err.Error())` with no prefix, or `err` itself if it is a status error, so the builder chose the
  description of `ClientConn.Invoke`'s error, `handlerDescs`' included, and its dynamic type:
  `examples/axiomcx/resolverbuild`.) Persistent: grpc builds the resolver again each
  time the connection leaves idleness (`exitIdleMode`, after an `enterIdleMode` closed it: the model
  may enter idleness after any call), each `Build` after the previous resolver's `Close`, both under
  the connection's `idleMu`.
So every address the resolver reports, and so every address an attempt dials, is among `addrs`, and
every service config it reports is grpc's parse of round robin's (no method config). -/
def grpcResolverAt (rb : GoInterface) (scheme : GoString) (addrs : List GoString) : IProp GF :=
  iprop(∃ (S : IProp GF) (ii : GoInterfaceOk), ⌜rb = GoInterface.ok ii⌝ ∗ S ∗
    ⌜go.typeSetContains ii.ty google_golang_org.grpc.resolver.AuthorityOverrider.ty = false⌝ ∗
    ⌜grpcSchemeOk scheme⌝ ∗
    {{ S }} (App (Val #(methods ii.ty go!"Scheme" ii.v)) (Val #())) {{ RET #scheme; S }} ∗
    (□ ∀ (tgt : Target) (ccv : GoInterface) (opts : BuildOptions),
      {{ S ∗ grpcResolverCCOk ccv addrs }}
        (App (App (App (Val #(methods ii.ty go!"Build" ii.v)) (Val #tgt)) (Val #ccv)) (Val #opts))
      {{ (res err : GoInterface), RET (PairV #res #err);
          ⌜err = GoInterface.nil⌝ ∗ grpcResolverBuilt res S }}))

/-- **The fields of grpc's `defaultDialOptions()` that `NewClient` reads** (pure; #81 group D stage 3,
2026-12-03; `dialoptions.go:727-741`): no interceptor, no chained interceptors, no (de)compressor, not
blocking, no authority, no call options, no default service config, no resolvers, the default scheme
`"dns"`; in `copts`, no transport credentials, credentials bundle, dialer, stats handlers or per-RPC
credentials, and buffers of 32768 bytes (`dialoptions.go:722-723`, `clientconn.go:142-143`; 2026-12-22). -/
def dialOptsDefault (d : google_golang_org.grpc.dialOptions) : Prop :=
  d.unaryInt' = zero_val GoFunc ∧ d.streamInt' = zero_val GoFunc ∧ d.chainUnaryInts' = slice.nil ∧
    d.chainStreamInts' = slice.nil ∧ d.compressorV0' = GoInterface.nil ∧ d.dc' = GoInterface.nil ∧
    d.block' = false ∧ d.authority' = [] ∧ d.callOptions' = slice.nil ∧
    d.defaultServiceConfigRawJSON' = null ∧ d.resolvers' = slice.nil ∧ d.defaultScheme' = go!"dns" ∧
    d.copts'.TransportCredentials' = GoInterface.nil ∧ d.copts'.CredsBundle' = GoInterface.nil ∧
    d.copts'.Dialer' = zero_val GoFunc ∧ d.copts'.StatsHandlers' = slice.nil ∧
    d.copts'.PerRPCCredentials' = slice.nil ∧
    d.copts'.WriteBufferSize' = W64 32768 ∧ d.copts'.ReadBufferSize' = W64 32768

/-- **The per-RPC credentials `pc`'s `RequireTransportSecurity()` returns** (persistent; #81 group D stage 3,
2026-12-03): `pc` is not `nil`, and the call of its dynamic type's method returns. Stated over the method
the interface call resolves to (`#(methods i.ty "RequireTransportSecurity" i.v)`, what a caller's
`wp_auto` leaves after `MethodResolve`'s step), as bbolt's `ifaceCall`, as is `perRPCCredsOk`'s second part
since 2026-12-03 (ledger, "`perRPCCredsOk` is stated over the unresolved interface call"), which gives it
(`perRPCCredsOk_pcRtsOk`). -/
def pcRtsOk (pc : GoInterface) : IProp GF :=
  iprop(∃ i : GoInterfaceOk, ⌜pc = GoInterface.ok i⌝ ∗
    □ ∀ Ψ : val → IProp GF, ▷ (∀ b : Bool, Ψ #b) -∗
      WP (App (Val #(methods i.ty go!"RequireTransportSecurity" i.v)) (Val #())) {{ Ψ }})

instance pcRtsOk_persistent (pc : GoInterface) : Persistent (pcRtsOk (GF := GF) pc) := by
  unfold pcRtsOk; infer_instance

/-- The per-RPC credentials' contract at the dial gives `pcRtsOk` (both are stated over the resolved
method). -/
theorem perRPCCredsOk_pcRtsOk (pc : GoInterface) (Ok : IProp GF → Prop) (Q : GrpcMd → IProp GF) :
    perRPCCredsOk pc Ok Q ⊢ pcRtsOk pc := by
  unfold perRPCCredsOk pcRtsOk
  iintro ⟨%i, %Hpc, -, #Hrts⟩
  iexists i
  isplitr
  · ipureintro; exact Hpc
  iintro !> %Ψ HΨ
  iapply Hrts
  · ipureintro; trivial
  · inext
    iintro %b -
    iapply HΨ

/-- **The resolver builder `ii`'s `Scheme()` returns `sch`**, given its state `S` and giving it back
(`grpcResolverAt`'s first contract, at the dynamic type's method). -/
def builderSchemeOk (ii : GoInterfaceOk) (sch : GoString) (S : IProp GF) : IProp GF :=
  iprop({{ S }} (App (Val #(methods ii.ty go!"Scheme" ii.v)) (Val #())) {{ RET #sch; S }})

/-- **`o` with the fields of grpc's `dialOptions` a descriptor `d` may set taken from `o'`**: the one
field its option's closure assigns in grpc-go v1.84.0 (`dialoptions.go`; `WithInsecure` and
`WithTransportCredentials`: `copts.TransportCredentials`, `WithKeepaliveParams`:
`copts.KeepaliveParams`, `WithNoProxy`: `useProxy`, `WithLocalDNSResolution`:
`enableLocalDNSResolution`, ...); every other field is `o`'s. -/
def dialOptsFrom (d : GrpcDialOpt) (o o' : google_golang_org.grpc.dialOptions) :
    google_golang_org.grpc.dialOptions :=
  match d with
  | .unaryInterceptor _ => { o with unaryInt' := o'.unaryInt' }
  | .streamInterceptor _ => { o with streamInt' := o'.streamInt' }
  | .resolvers _ => { o with resolvers' := o'.resolvers' }
  | .perRPCCreds _ =>
    { o with copts' := { o.copts' with PerRPCCredentials' := o'.copts'.PerRPCCredentials' } }
  | .transportCreds _ | .insecure =>
    { o with copts' := { o.copts' with TransportCredentials' := o'.copts'.TransportCredentials' } }
  | .keepalive =>
    { o with copts' := { o.copts' with KeepaliveParams' := o'.copts'.KeepaliveParams' } }
  | .noProxy => { o with useProxy' := o'.useProxy' }
  | .defaultScheme _ => { o with defaultScheme' := o'.defaultScheme' }
  | .localDNS => { o with enableLocalDNSResolution' := o'.enableLocalDNSResolution' }

/-- **Every field of grpc's `dialOptions` other than the one a descriptor `d` may set is unchanged**
(`dialOptsFrom`). It is total over the struct (and over `copts`), not a list of the fields the
descriptors are about: `NewClient`'s spec claims no error and `block = false` from the descriptors
alone, so an option closure that set any other field (`block`, `timeout`, `copts.CredsBundle`,
`defaultServiceConfigRawJSON`, ...) must not be provable to do a descriptor (h64's review, caveat C1,
`notes/axiom-review/grpc-dial-b.md`). -/
def dialOptsKeep (d : GrpcDialOpt) (o o' : google_golang_org.grpc.dialOptions) : Prop :=
  o' = dialOptsFrom d o o'

/-- **`c` is grpc's insecure transport credentials** (pure; quepaxa-dial, 2026-12-01): a value of
`credentials/insecure`'s type `insecureTC` (what `insecure.NewCredentials()` returns), whose `Info()`
is `{SecurityProtocol: "insecure"}` (no server name) and whose handshakes do nothing. The payload is a
value, not a panic (#81 group D stage 3, 2026-12-03, ledger: a call of its `Info()` steps only on one;
`insecure.NewCredentials()`'s `insecureTC{}` is). -/
def insecureCredsIs (c : GoInterface) : Prop :=
  ∃ v : val, v.isPanic = false ∧
    c = interface.mkOk google_golang_org.grpc.credentials.insecure.insecureTC.ty v

/-- What an interceptor option sets (`unaryInt`, `streamInt`), what `WithNoProxy` sets (`useProxy`
false), what `WithInsecure` sets (the transport credentials, grpc's insecure ones), what
`WithTransportCredentials(c)` sets (the transport credentials, `c`), what
`withDefaultScheme(s)` sets (`defaultScheme`, `s`) and what `WithLocalDNSResolution` sets
(`enableLocalDNSResolution`); nothing for the other descriptors. -/
def dialOptSets (d : GrpcDialOpt) (o' : google_golang_org.grpc.dialOptions) : Prop :=
  match d with
  | .unaryInterceptor ic => o'.unaryInt' = ic
  | .streamInterceptor ic => o'.streamInt' = ic
  | .noProxy => o'.useProxy' = false
  | .insecure => insecureCredsIs o'.copts'.TransportCredentials'
  | .transportCreds c => o'.copts'.TransportCredentials' = c
  | .defaultScheme s => o'.defaultScheme' = s
  | .localDNS => o'.enableLocalDNSResolution' = true
  | _ => True

end defs2

-- (#102, 2026-12-25) for any `hlc`: k8s's `checkClientOk`, a package's fact, says them of a client
section opts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What the closure `f` of a dial option `d` does to `*dialOptions`** (persistent; phase 7 S1,
`notes/phase7-plan.md`: grpc is the model's, `models/grpc`): applied to `p ↦ dopt`, it returns with
`p ↦ dopt'`, where `dopt'` sets what `d` sets (`.unaryInterceptor ic`: `unaryInt` is `ic`; likewise
`.streamInterceptor`; `.resolvers rbs`: the resolvers, whose elements `us` and capacity it is given,
are `us ++ rbs`; `.perRPCCreds pc`: the per-RPC credentials, likewise, `cs ++ [pc]`;
`.transportCreds c`: the transport credentials, to `c`; `.keepalive`: the keepalive parameters, to a
value no descriptor is about) and keeps every other field (`dialOptsKeep`). -/
def dialOptFnOk (f : GoFunc) : GrpcDialOpt → IProp GF
  | .resolvers rbs => iprop(□ ∀ (p : Loc) (dopt : google_golang_org.grpc.dialOptions)
      (us : List GoInterface) (Φ : val → IProp GF),
      p ↦ dopt -∗ dopt.resolvers' ↦* us -∗ ownSliceCap GoInterface dopt.resolvers' (DFrac.own 1) -∗
      ▷ (∀ dopt' : google_golang_org.grpc.dialOptions, p ↦ dopt' -∗
        dopt'.resolvers' ↦* (us ++ rbs) -∗ ownSliceCap GoInterface dopt'.resolvers' (DFrac.own 1) -∗
        ⌜dialOptsKeep (.resolvers rbs) dopt dopt'⌝ -∗ Φ #()) -∗
      WP (App (Val #f) (Val #p)) {{ Φ }})
  | .perRPCCreds pc => iprop(□ ∀ (p : Loc) (dopt : google_golang_org.grpc.dialOptions)
      (cs : List GoInterface) (Φ : val → IProp GF),
      p ↦ dopt -∗ dopt.copts'.PerRPCCredentials' ↦* cs -∗
      ownSliceCap GoInterface dopt.copts'.PerRPCCredentials' (DFrac.own 1) -∗
      ▷ (∀ dopt' : google_golang_org.grpc.dialOptions, p ↦ dopt' -∗
        dopt'.copts'.PerRPCCredentials' ↦* (cs ++ [pc]) -∗
        ownSliceCap GoInterface dopt'.copts'.PerRPCCredentials' (DFrac.own 1) -∗
        ⌜dialOptsKeep (.perRPCCreds pc) dopt dopt'⌝ -∗ Φ #()) -∗
      WP (App (Val #f) (Val #p)) {{ Φ }})
  | d => iprop(□ ∀ (p : Loc) (dopt : google_golang_org.grpc.dialOptions) (Φ : val → IProp GF),
      p ↦ dopt -∗ ▷ (∀ dopt' : google_golang_org.grpc.dialOptions, p ↦ dopt' -∗
        ⌜dialOptSets d dopt' ∧ dialOptsKeep d dopt dopt'⌝ -∗ Φ #()) -∗
      WP (App (Val #f) (Val #p)) {{ Φ }})

instance dialOptFnOk_persistent (f : GoFunc) (d : GrpcDialOpt) :
    Persistent (dialOptFnOk (GF := GF) f d) := by
  cases d <;> unfold dialOptFnOk <;> infer_instance

/-- **The dial option `o` does `d`** (persistent; a definition since phase 7 S1, 2026-11-22: grpc's
`*funcDialOption`, read-only, whose closure does `d`, `dialOptFnOk`; introduced by the option
constructors' specs). -/
def grpcDialOptIs (o : GoInterface) (d : GrpcDialOpt) : IProp GF :=
  iprop(∃ (l : Loc) (f : GoFunc),
    ⌜o = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.funcDialOption.ty) #l⌝ ∗
    l ↦□ google_golang_org.grpc.funcDialOption.mk f ∗ dialOptFnOk f d)

instance grpcDialOptIs_persistent (o : GoInterface) (d : GrpcDialOpt) :
    Persistent (grpcDialOptIs (GF := GF) o d) := by
  unfold grpcDialOptIs; infer_instance

/-- **The slice `sl` of dial options, read-only, doing `ds`** (persistent). -/
def dialOptsAt (sl : GoSlice) (ds : List GrpcDialOpt) : IProp GF :=
  iprop(∃ os : List GoInterface, sl ↦*□ os ∗ [∗list] o;d ∈ os;ds, grpcDialOptIs o d)

instance dialOptsAt_persistent (sl : GoSlice) (ds : List GrpcDialOpt) :
    Persistent (dialOptsAt (GF := GF) sl ds) := by
  unfold dialOptsAt; infer_instance

end opts

section defs3
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open google_golang_org.grpc.resolver (Address Endpoint State Target BuildOptions ResolveNowOptions)

/-- **A dial whose one resolver is `rb`** (pure): every `WithResolvers` of the dial gives `rb` alone,
and one does. (grpc-trusted-T, T7, 2026-11-24) Until then it also required the dial's stream
interceptors to be etcd's, and one (G2: `NewStream`'s post stated the metadata etcd's `withVersion`
adds); `NewStream` now states the attempt's metadata from the connection's options
(`grpcConnOpts`; since phase7-s3-interceptor, the interceptor over grpc's streamer), so `NewClient` dials with any interceptors. -/
def dialOk (ds : List GrpcDialOpt) (rb : GoInterface) : Prop :=
  (∀ rbs, GrpcDialOpt.resolvers rbs ∈ ds → rbs = [rb]) ∧ GrpcDialOpt.resolvers [rb] ∈ ds

/-- **A byte grpc's `passthrough` target keeps as it is** (pure): an ASCII letter or digit, or one of
`.`, `-`, `_`, `:`, `[`, `]`. `url.Parse` leaves a path of these bytes unchanged (no `%` escape, no
`?` query, no `#` fragment, no control byte, no `/`), so the passthrough resolver's
`Target.Endpoint()` (the path less its leading `/`) is the address itself. -/
def passthroughByteOk (b : w8) : Prop :=
  (48 ≤ b.toNat ∧ b.toNat ≤ 58) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 91) ∨ b.toNat = 93 ∨
    (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b.toNat = 45 ∨ b.toNat = 46 ∨ b.toNat = 95

/-- **A dial to the address `a` through grpc's `passthrough` resolver** (pure; grpc-trusted-T, T7,
2026-11-24): the target is `passthrough:///a`, `a` a non-empty address of `passthroughByteOk` bytes,
and the dial sets no resolver (`WithResolvers` would be looked up first): grpc resolves the target to
the one address `a` (`addrs = [a]`) with no service config, so no retry policy. True of grpc-go v1.84
and the model (`models/grpc`, `clientconn.go` `parseTargetAndFindResolver`: the target parses, its
scheme `passthrough` is the global registry's, which `internal/resolver/passthrough` registers at
init and no verified program re-registers, `resolver.Register` having no spec here;
`passthrough.go`'s resolver sends `[{Addr: target.Endpoint()}]` once and nothing else). -/
def dialPassthrough (ds : List GrpcDialOpt) (target : GoString) (addrs : List GoString) : Prop :=
  (∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) ∧
    ∃ a : GoString, a ≠ [] ∧ (∀ b ∈ a, passthroughByteOk b) ∧
      target = go!"passthrough:///" ++ a ∧ addrs = [a]

/-- The default scheme a descriptor sets, if it sets one. -/
def GrpcDialOpt.schemeOf : GrpcDialOpt → Option GoString
  | .defaultScheme s => some s
  | _ => none

/-- **A dial to the address `target` through grpc's `passthrough` resolver as the dial's default scheme**
(pure; quepaxa-dial, 2026-12-01: `DialContext`'s form, `grpc.Dial("127.0.0.1:7627", …)`): the dial sets
no resolver, its last `withDefaultScheme` is `"passthrough"`, and `target` is a non-empty address of
`passthroughByteOk` bytes whose first byte is a digit. `url.Parse` finds no scheme in it (a scheme
starts with a letter: it fails, a first path segment holding a colon, or parses with the empty scheme,
which no resolver is registered for), so `NewClient` falls back to `defaultScheme + ":///" + target`
(`initParsedTargetAndResolverBuilder`), grpc's global `passthrough` builder, whose resolver reports the
one address `target` (`addrs = [target]`) with no service config. Assumed, as for `dialPassthrough`:
no verified program calls `resolver.SetDefaultScheme` (which would override the dial's default scheme)
or `resolver.Register` (neither has a spec). -/
def dialDefaultPassthrough (ds : List GrpcDialOpt) (target : GoString) (addrs : List GoString) : Prop :=
  (∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) ∧
    (ds.filterMap GrpcDialOpt.schemeOf).getLast? = some go!"passthrough" ∧
    (∀ b ∈ target, passthroughByteOk b) ∧
    (∃ (b : w8) (rest : GoString), target = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
    addrs = [target]

/-- Whether a descriptor sets the transport credentials: to grpc's insecure ones (`some none`,
`WithInsecure`) or to `c` (`some (some c)`, `WithTransportCredentials(c)`). -/
def GrpcDialOpt.credsSetOf : GrpcDialOpt → Option (Option GoInterface)
  | .insecure => some none
  | .transportCreds c => some (some c)
  | _ => none

/-- **A dial whose transport credentials are grpc's insecure ones** (pure): the last option setting
them is a `WithInsecure()`. -/
def dialInsecure (ds : List GrpcDialOpt) : Prop :=
  (ds.filterMap GrpcDialOpt.credsSetOf).getLast? = some none

/-- **A dial whose transport credentials, if it sets any, are grpc's insecure ones** (pure; since
2026-12-02, `notes/axiom-review/grpc-creds-peer.md`): if the last option setting them is a
`WithTransportCredentials(c)`, then `c` is grpc's insecure credentials (`insecureCredsIs c`); if it is
a `WithInsecure()`, they are. A dial setting none fails (`errNoTransportSecurity`). `NewClient`'s
premise. -/
def dialCredsInsecure (ds : List GrpcDialOpt) : Prop :=
  ∀ c, (ds.filterMap GrpcDialOpt.credsSetOf).getLast? = some (some c) → insecureCredsIs c

/-- A `WithInsecure()` dial is one with insecure credentials. -/
theorem dialCredsInsecure_of_dialInsecure (ds : List GrpcDialOpt) (h : dialInsecure ds) :
    dialCredsInsecure ds := by
  intro c hc
  unfold dialInsecure at h
  rw [h] at hc
  cases hc

/-- **A dial with `WithTransportCredentials(c)` of grpc's insecure credentials, and no option setting
credentials after it**, is one with insecure credentials. -/
theorem dialCredsInsecure_split (pre post : List GrpcDialOpt) (c : GoInterface)
    (hc : insecureCredsIs c) (hpost : post.filterMap GrpcDialOpt.credsSetOf = []) :
    dialCredsInsecure (pre ++ GrpcDialOpt.transportCreds c :: post) := by
  intro c' h
  simp [List.filterMap_append, GrpcDialOpt.credsSetOf, hpost] at h
  subst h
  exact hc

/-- No-proxy options set no transport credentials. -/
theorem credsSetOf_noProxy (n : Nat) :
    (List.replicate n GrpcDialOpt.noProxy).filterMap GrpcDialOpt.credsSetOf = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.filterMap_cons, GrpcDialOpt.credsSetOf, ih]

/-- **A dial whose last credentials option is `WithTransportCredentials(c)` of grpc's insecure
credentials** is one with insecure credentials. -/
theorem dialCredsInsecure_of_last (ds : List GrpcDialOpt) (c : GoInterface)
    (hl : (ds.filterMap GrpcDialOpt.credsSetOf).getLast? = some (some c)) (hc : insecureCredsIs c) :
    dialCredsInsecure ds := by
  intro c' hc'
  rw [hl] at hc'
  cases hc'
  exact hc

/-- **A dial `NewClient` makes without error, through grpc's `passthrough` resolver** (pure;
quepaxa-dial, 2026-12-01): insecure transport credentials (`dialInsecure`: non-nil, no credentials
bundle, `Info().SecurityProtocol` `"insecure"`), no per-RPC credentials, and a passthrough target
(explicit, `dialPassthrough`, or by the default scheme, `dialDefaultPassthrough`) with a non-empty
endpoint. `NewClient`'s error paths are then all excluded: the target parses and resolves
(`initParsedTargetAndResolverBuilder`), `validateTransportCredentials` finds credentials and, as they
are insecure, checks the per-RPC credentials (none), and `initAuthority` errs only on an authority
option (`WithAuthority`, no descriptor) differing from the credentials' server name (insecure's is
empty). And `ClientConn.exitIdleMode` builds the passthrough resolver, which errs only on an empty
endpoint. -/
def dialNoErr (ds : List GrpcDialOpt) (target : GoString) : Prop :=
  dialInsecure ds ∧ credsOfDial ds = [] ∧
    ∃ addrs, dialPassthrough ds target addrs ∨ dialDefaultPassthrough ds target addrs

/-- **The connection's options a call's behavior depends on** (grpc-trusted-T, T7, 2026-11-24):
its unary interceptor chain, its stream interceptor (the last `WithStreamInterceptor`'s, or none),
its per-RPC credentials. -/
structure GrpcConnOpts where
  unaryIcs : List GoFunc
  streamIc : Option GoFunc
  creds : List GoInterface

/-- The stream interceptor a descriptor sets, if it sets one. -/
def GrpcDialOpt.streamOf : GrpcDialOpt → Option GoFunc
  | .streamInterceptor ic => some ic
  | _ => none

/-- **The stream interceptor of a dial with the options `ds`**: the last `WithStreamInterceptor`'s
(grpc's `dopts.streamInt`; no descriptor sets a chained one), or none. -/
def streamIcOf (ds : List GrpcDialOpt) : Option GoFunc :=
  (ds.filterMap GrpcDialOpt.streamOf).getLast?

/-- **The options of a connection dialed with `ds`**. -/
def connOptsOf (ds : List GrpcDialOpt) : GrpcConnOpts :=
  ⟨unaryIcsOf ds, streamIcOf ds, credsOfDial ds⟩



/-- Keepalive sets no resolver: a dial with it is `NewClient`'s if the dial without it is. -/
theorem dialOk_keepalive (ds : List GrpcDialOpt) (rb : GoInterface) :
    dialOk ds rb → dialOk (.keepalive :: ds) rb := by
  intro ⟨h2, h3⟩
  refine ⟨fun rbs h => h2 rbs ?_, List.mem_cons_of_mem _ h3⟩
  simpa using h

/-- Per-RPC credentials set no resolver: a dial with them is `NewClient`'s if the dial without them
is. -/
theorem dialOk_perRPCCreds (ds : List GrpcDialOpt) (rb : GoInterface) (pc : GoInterface) :
    dialOk ds rb → dialOk (ds ++ [.perRPCCreds pc]) rb := by
  intro ⟨h2, h3⟩
  refine ⟨fun rbs h => h2 rbs ?_, List.mem_append_left _ h3⟩
  simpa using h

/-- **A byte of a target's host that `url.Parse` accepts as it is** (pure; #81 group D, 2026-12-03,
7368209507): an ASCII letter or digit, `.`, `_` or `-` (no `%` escape, no `:` port, no `@` user
info, no `[` literal, no byte `url.Parse` rejects in a host). -/
def grpcHostByteOk (b : w8) : Prop :=
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
    b.toNat = 45 ∨ b.toNat = 46 ∨ b.toNat = 95

/-- **A target of the scheme `scheme` whose host `url.Parse` accepts** (pure; #81 group D, 2026-12-03,
7368209507, ledger "`dialTargetOk`'s resolver arm admits targets grpc resolves through the global `dns`
resolver"): `scheme://h/p` with `h` non-empty over `grpcHostByteOk`. `url.Parse` then fails only on
bytes of `p` (a control byte, a bad `%` escape), which grpc's fallback target
`defaultScheme + ":///" + target` repeats in its own path, so the fallback fails too: the target is
never resolved through another scheme's resolver (the global `dns`'s, the default). -/
def grpcTargetHostOk (scheme target : GoString) : Prop :=
  ∃ h p : GoString, h ≠ [] ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
    target = scheme ++ go!"://" ++ h ++ go!"/" ++ p

/-- **How `NewClient` finds the target's addresses** (persistent; grpc-trusted-T, T7, 2026-11-24): the
dial's one resolver `rb` (`dialOk`), which resolves the target's scheme `scheme` to `addrs`
(`grpcResolverAt`, taken), the target `scheme://h/p` with a host `url.Parse` accepts
(`grpcTargetHostOk`; #81 group D, 2026-12-03: until then only the prefix `scheme://`, which admitted
targets grpc resolves through its global `dns` resolver), or grpc's `passthrough` resolver
(`dialPassthrough`), or (quepaxa-dial, 2026-12-01) grpc's `passthrough` resolver as the dial's
default scheme (`dialDefaultPassthrough`). -/
def dialTargetOk (ds : List GrpcDialOpt) (target : GoString) (rb : GoInterface) (scheme : GoString)
    (addrs : List GoString) : IProp GF :=
  iprop((⌜dialOk ds rb ∧ grpcTargetHostOk scheme target⌝ ∗ grpcResolverAt rb scheme addrs) ∨
    ⌜dialPassthrough ds target addrs⌝ ∨ ⌜dialDefaultPassthrough ds target addrs⌝)

/-! ## The connection (#81 group D, 2026-12-03: `grpcConn`, `grpcConnOptsRaw`, `grpcConnFresh`
defined; until then an axiom and opaques) -/

open google_golang_org.grpc (ClientConn dialOptions ccResolverWrapper connectivityStateManager
  clientTransportStream)

/-- **The unary interceptor a chain of at most one leaves in `dopts.unaryInt`** (the model's
`chainUnaryClientInterceptors`, `clientconn.go:326-344`): none (`nil`) or the one. -/
def unaryIntOf : List GoFunc → GoFunc
  | [] => zero_val GoFunc
  | ic :: _ => ic

/-- The function literal `chainStreamClientInterceptors(cc)` stores in `dopts.streamInt` for a chain
of two or more (`clientconn.go:372`), as the translation has it: the term of its `func(ctx, desc, cc,
method, streamer, opts...)`, whose one free variable is the captured `interceptors` (checked on the term when written,
2026-12-03; `chainStreamClientLam_isLam` checks that the match finds it).
(Precedent: `InvGrpcServer.lean`'s `chainStreamLam`, the server side's.) -/
noncomputable def chainStreamClientLam : Expr :=
  match google_golang_org.grpc.chainStreamClientInterceptors.impl with
  | (.RecV _ _ (.App _ (.App _ (.App (.Rec _ _ (.App (.Rec _ _ (.App (.Rec _ _ (.App (.App _ (.Rec
      _ _ (.App (.App _ (.Rec _ _ (.App (.Rec _ _ (.App (.App _ (.Rec _ _ (.App (.Rec _ _ (.App _
      (.If _ _ (.If _ _ (.App _ lam))))) _))) _)) _))) _))) _)) _)) _)) _)))) => lam
  | _ => .Val (.LitV .LitPoison)

/-- The match of `chainStreamClientLam` finds the literal (`func(ctx, …)`), not the fallback: a
retranslation that moves it breaks this, not the definitions over it. -/
theorem chainStreamClientLam_isLam : ∃ e, chainStreamClientLam = Expr.Rec BAnon "ctx" e :=
  ⟨_, rfl⟩

/-- **The chained stream interceptor over the cell `il`** (the variable `interceptors` of
`chainStreamClientInterceptors`, holding the chain's slice): exactly the closure value Go stores in
`cc.dopts.streamInt`, `il` its captured cell. -/
noncomputable def chainStreamClientClosure (il : Loc) : GoFunc :=
  match subst "interceptors" #il chainStreamClientLam with
  | .Rec f x e => func.mk f x e
  | _ => func.nil

/-- **The stream interceptor chain in `dopts.streamInt`** (persistent): the model's
`chainStreamClientInterceptors` (`clientconn.go:357-376`) always appends `defaultStreamInterceptor`:
with no stream interceptor `streamInt` is it; with one, `si`, `streamInt` is the chaining closure
(`chainStreamClientClosure p`) over its own captured cell `p`, which holds, read-only, the slice
`[si, defaultStreamInterceptor]`. (#81 group D, 2026-12-03, r12's U1: the closure's identity ties the
cell to `f`, the connection's own `dopts.streamInt`; without it the cells of another connection's
chain could be substituted, `notes/axiom-review/grpc-d3-conn-review.md`.) A `nil` interceptor
(`WithStreamInterceptor(nil)`, `some nil`) is no interceptor: `chainStreamClientInterceptors` tests
`dopts.streamInt != nil`, so `streamInt` is `defaultStreamInterceptor` (#81 group D stage 3, 2026-12-03,
r13's N1, ledger; until then `some nil` claimed the chaining closure, false of the heap). -/
def streamChainIs (f : GoFunc) : Option GoFunc → IProp GF
  | none => iprop(⌜f = (functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)⌝)
  | some si => iprop((⌜si = zero_val GoFunc⌝ ∗
        ⌜f = (functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)⌝) ∨
      (⌜si ≠ zero_val GoFunc⌝ ∗ ∃ (p : Loc) (sl : GoSlice), ⌜f = chainStreamClientClosure p⌝ ∗ p ↦□ sl ∗
        sl ↦*□ [si, (functions google_golang_org.grpc.defaultStreamInterceptor [] : GoFunc)]))

/-- The raw fact behind `grpcConnOpts` (#81 group D, 2026-12-03, a definition; until then an opaque
made only by `grpc.NewClient`'s axiom): the connection's options (`conn.dopts`, read-only from
`NewClient` on) have `d`'s unary interceptor chain (at most one: `dopts.unaryInt`), stream chain
(`streamChainIs`) and per-RPC credentials (the read-only slice). -/
def grpcConnOptsRaw (conn : Loc) (d : GrpcConnOpts) : IProp GF :=
  iprop(∃ dopt : dialOptions, structFieldRef ClientConn go!"dopts" conn ↦□ dopt ∗
    ⌜d.unaryIcs.length ≤ 1 ∧ dopt.unaryInt' = unaryIntOf d.unaryIcs⌝ ∗
    dopt.copts'.PerRPCCredentials' ↦*□ d.creds ∗ streamChainIs dopt.streamInt' d.streamIc)

instance streamChainIs_persistent (f : GoFunc) (si : Option GoFunc) :
    Persistent (streamChainIs (GF := GF) f si) := by
  cases si <;> unfold streamChainIs <;> infer_instance

instance grpcConnOptsRaw_persistent (conn : Loc) (d : GrpcConnOpts) :
    Persistent (grpcConnOptsRaw (GF := GF) conn d) := by
  unfold grpcConnOptsRaw; infer_instance

/-- **The connection `conn` was dialed with the options `d`** (persistent; grpc-trusted-T, T7,
2026-11-24; `grpc.NewClient`'s post, `connOptsOf ds`, beside `grpcConn conn addrs (unaryIcsOf ds) …`):
its unary interceptors, its stream interceptor and its per-RPC credentials are `d`'s. Only
`NewClient` makes it, once per connection, so every such fact of `conn` names the options it was
dialed with. What `ClientConn.NewStream` states the attempt's metadata and errors from. -/
def grpcConnOpts (conn : Loc) (d : GrpcConnOpts) : IProp GF := iprop(□ grpcConnOptsRaw conn d)

instance grpcConnOpts_persistent (conn : Loc) (d : GrpcConnOpts) :
    Persistent (grpcConnOpts (GF := GF) conn d) := by
  unfold grpcConnOpts; infer_instance

/-- **The resolver builder `rb` builds, at the connection's parsed target `pt`, a resolver of
addresses among `addrs`** (persistent): `grpcResolverAt`'s `Build` contract at `pt`, for the builder's
state `S` (held by `cc.idleMu`'s invariant while no resolver is built). `NewClient` gives it from the
dial's resolver (`grpcResolverAt`, at any target) or proves it of grpc's `passthrough` builder (`S`
empty, `addrs` the target's one address, not empty: the builder fails only on an empty endpoint). As
`grpcResolverAt`'s since 2026-12-22, the build does not fail. -/
def connBuilderOk (rb : GoInterface) (pt : Target) (addrs : List GoString) (S : IProp GF) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜rb = GoInterface.ok ii⌝ ∗
    □ ∀ (ccv : GoInterface) (opts : BuildOptions),
      {{ S ∗ grpcResolverCCOk ccv addrs }}
        (App (App (App (Val #(methods ii.ty go!"Build" ii.v)) (Val #pt)) (Val #ccv)) (Val #opts))
      {{ (res err : GoInterface), RET (PairV #res #err);
          ⌜err = GoInterface.nil⌝ ∗ grpcResolverBuilt res S }})

/-- **The connectivity state manager `csm`** (persistent): its mutex guards its state and its
notification channel, `nil` or a broadcast channel not closed yet (`updateState` closes it on a change;
`getNotifyChan` makes one). -/
def csMgrOk (csm : Loc) : IProp GF :=
  iprop(∃ γm, sync.isMutex γm (structFieldRef connectivityStateManager go!"mu" csm)
    iprop(∃ (st : google_golang_org.grpc.connectivity.State) (ch : GoChan),
      structFieldRef connectivityStateManager go!"state" csm ↦ st ∗
      structFieldRef connectivityStateManager go!"notifyChan" csm ↦ ch ∗
      (⌜ch = zero_val GoChan⌝ ∨ ∃ γc : ChanNames, ownBroadcastChan ch γc iprop(True) Broadcast.Pending)))

/-- **The resolver wrapper `ccr`'s mutable state** (its mutex's invariant): whether it is closed,
every address reported since its build (an owned slice, each among `addrs`: `grpcAddrIn`), the
resolver's error, and the notification channel of the attempts waiting for an update (a broadcast
channel, closed and replaced at each update). -/
def ccrLockInv (ccr : Loc) (addrs : List GoString) : IProp GF :=
  iprop(∃ (closed : Bool) (sl : GoSlice) (ads : List Address) (e : GoInterface) (ch : GoChan)
      (γc : ChanNames),
    structFieldRef ccResolverWrapper go!"closed" ccr ↦ closed ∗
    structFieldRef ccResolverWrapper go!"addrs" ccr ↦ sl ∗ sl ↦* ads ∗
    ownSliceCap Address sl (DFrac.own 1) ∗ ⌜∀ a ∈ ads, grpcAddrIn addrs a⌝ ∗
    structFieldRef ccResolverWrapper go!"err" ccr ↦ e ∗
    structFieldRef ccResolverWrapper go!"notify" ccr ↦ ch ∗
    ownBroadcastChan ch γc iprop(True) Broadcast.Pending)

/-- **The resolver wrapper `ccr` of the connection `conn`** (persistent): its connection, read-only,
and its mutex (`ccrLockInv`). Persistent, as the resolver's goroutines may call it back after it is
closed. -/
def ccrOk (ccr conn : Loc) (addrs : List GoString) : IProp GF :=
  iprop(structFieldRef ccResolverWrapper go!"cc" ccr ↦□ conn ∗
    (∃ γm, sync.isMutex γm (structFieldRef ccResolverWrapper go!"mu" ccr) (ccrLockInv ccr addrs)))

/-- **`cc.idleMu`'s invariant**: the current resolver wrapper `rw` (agreeing with `cc.mu`'s half of
`γ.wrap`); with none (idle or closed), the builder's state `S`; with one, its persistent part and its
resolver field: not built yet or failed (`nil`, with `S`), or a built resolver that gives `S` back
when closed (`grpcResolverBuilt`). -/
def connIdleInv (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (S : IProp GF) : IProp GF :=
  iprop(∃ rw : Loc, dghostVar γ.wrap (DFrac.own (1 : Qp).half) rw ∗
    ((⌜rw = null⌝ ∗ S) ∨
      (⌜rw ≠ null⌝ ∗ ccrOk rw conn addrs ∗ ∃ r : GoInterface,
        structFieldRef ccResolverWrapper go!"resolver" rw ↦ r ∗
        ((⌜r = GoInterface.nil⌝ ∗ S) ∨ grpcResolverBuilt r S))))

/-- **An attempt's open stream `k` can be closed** (persistent): `k.closeStream(err, false, st, nil)`
returns, for an error `err` that is `st.Err()` of a read-only status `st` of a code other than `OK`
(`status.grpcStatusIs`: `&Error{s: st}`, what `(*Status).Err()` returns for such a status). What
`ClientConn.Close` does to each open stream: `st := transportFailure(errConnClosing.Error())`, a code of
`transportFailureCodes` (none is `OK`), and `err := st.Err()` (`models/grpc/clientconn.go:653-656`).
(#81 group C, C-F2, 2026-12-03; ledger: until then for any error and status, `io.EOF` and `OK`
included, so that the stream's end could carry no fact.) -/
def streamCloseOk (k : Loc) : IProp GF :=
  iprop(□ ∀ (e : GoInterface) (st : Loc),
    {{ ∃ (ee : GoInterfaceOk) (c : w32) (m : GoString), ⌜e = GoInterface.ok ee⌝ ∗
        status.grpcStatusIs ee st c m ∗ ⌜(#c : val) ≠ google_golang_org.grpc.codes.OK⌝ }}
      (App (App (App (App (Val (k @!! go.GoType.PointerType clientTransportStream.ty @!!
        go!"closeStream")) (Val #e)) (Val #false)) (Val #st)) (Val #(zero_val GoMap)))
    {{ RET #(); True }})

/-- **`cc.mu`'s write side** (in an invariant, exchanged for the whole of `sc` by the writer,
`connMuInv`): the current resolver wrapper (`γ.wrap`'s other half; `nil` while idle; when not `nil`,
the connection's, `ccrOk`, as `getTransportConn` reads it under `cc.mu` alone and locks its mutex:
r12's caveat 1), the idle flag,
the active calls, and the open streams: a map of streams each of which can be closed, or, once
`Close` ran, `nil` for good (`grpcConnClosedRaw`) with `NewClient`'s token released (`γ.fresh`
discarded): so the holder of the token (`grpcConnFresh`) knows the connection is open. -/
def connMuW (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) : IProp GF :=
  iprop(∃ (rw : Loc) (idle : Bool) (n : w64),
    structFieldRef ClientConn go!"resolverWrapper" conn ↦ rw ∗
    structFieldRef ClientConn go!"idle" conn ↦ idle ∗
    structFieldRef ClientConn go!"activeCalls" conn ↦ n ∗
    dghostVar γ.wrap (DFrac.own (1 : Qp).half) rw ∗ ⌜idle = true → rw = null⌝ ∗
    (⌜rw = null⌝ ∨ ccrOk rw conn addrs) ∗
    ((∃ (s : GoMap) (M : GMap Loc Unit),
        structFieldRef ClientConn go!"streams" conn ↦ s ∗ ⌜s ≠ zero_val GoMap⌝ ∗
        ownMap s (DFrac.own 1) M ∗ [∗map] k ↦ _u ∈ M, streamCloseOk k) ∨
      (grpcConnClosedRaw conn ∗ ⌜rw = null⌝ ∗ dghostVar γ.fresh DFrac.discard ())))

/-- The namespace of `cc.mu`'s write-side invariant. -/
def grpcConnMuN (γ : GrpcConnNames) : Namespace := ndot (ndot grpcConnN "mu") γ.fresh

/-- The namespace of `cc.mu`'s reader tokens. -/
def grpcConnRdN (γ : GrpcConnNames) : Namespace := ndot (ndot grpcConnN "rd") γ.fresh

/-- **`cc.mu`, a `sync.RWMutex`**: the guard over fractions of `sc` (always `nil`: the model applies no
service config; a reader, `GetMethodConfig`, reads it), whose writer exchanges the whole of `sc` for
the write side (`connMuW`, `grpcConnMuN`), and the reader tokens the guard's allocation made, in an
invariant a reader borrows one from (`grpcConnRdN`; the connection owns this stock,
`notes/bounds-plan.md`: whether its count bounds the readers is the readers' proof's, group C). -/
def connMuInv (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) : IProp GF :=
  iprop(sync.isRWMutexGuard (structFieldRef ClientConn go!"mu" conn)
      (fun q => iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own q} null)) ∗
    inv (grpcConnMuN γ)
      iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own 1} null ∨ connMuW conn γ addrs) ∗
    inv (grpcConnRdN γ) iprop(∃ n : Nat, [∗list] _x ∈ List.replicate n (),
      sync.ownRWMutex (structFieldRef ClientConn go!"mu" conn)
        (fun q => iprop(structFieldRef ClientConn go!"sc" conn ↦{DFrac.own q} null))))

/-- **The connection's context `ctx` and its cancel function `cancel`** (persistent; #81 group D,
2026-12-03, r12's caveat 3): what `NewClient`'s `context.WithCancel(context.Background())` returns
(`wp_WithCancel_Background` at `PDone' := True`): a context with no values and no deadline, done only
once canceled, and the function that cancels it (`Close`'s `defer cc.cancel()`); read by
`getTransportConn` (`cc.ctx.Done()`) and `dialAddr` (`context.WithTimeout(cc.ctx, …)`). -/
def connCtxOk (ctx : GoInterface) (cancel : GoFunc) : IProp GF :=
  iprop(∃ (c : GoInterfaceOk) (γc : context.ContextNames), ⌜ctx = GoInterface.ok c⌝ ∗
    context.isContext c { Values := ∅, Deadline := none, Done_gn := γc, PDone := iprop(True) } ∗
    context.cancelSpec cancel γc iprop(True))

instance connCtxOk_persistent (ctx : GoInterface) (cancel : GoFunc) :
    Persistent (connCtxOk (GF := GF) ctx cancel) := by
  unfold connCtxOk; infer_instance

/-- **The dial facts a connection's attempts rely on** (pure; #81 group D, 2026-12-03, r12's caveat
4), true of every connection `NewClient` returns: its transport credentials are grpc's insecure ones
(`NewClient`'s premise `dialCredsInsecure`, and `validateTransportCredentials` fails on none), and no
descriptor sets a credentials bundle, a dialer, a stats handler or a (de)compressor, so they keep
`defaultDialOptions`' zero values (and `NewClient` is stuck on a stats handler or a compressor):
`dialAddr` is stuck on other credentials, and with a custom dialer the peer would not be the
`*net.TCPAddr` `grpcWrotePeer` states. Its two buffer sizes are grpc's defaults (2026-12-22, ledger): no
descriptor sets them, and `math.MaxInt` panics in the transport (`examples/axiomcx/newstream`). -/
def connDialFactsOk (d : dialOptions) : Prop :=
  insecureCredsIs d.copts'.TransportCredentials' ∧ d.copts'.CredsBundle' = GoInterface.nil ∧
    d.copts'.Dialer' = zero_val GoFunc ∧ d.copts'.StatsHandlers'.len = 0 ∧
    d.compressorV0' = GoInterface.nil ∧ d.dc' = GoInterface.nil ∧
    d.copts'.WriteBufferSize' = W64 32768 ∧ d.copts'.ReadBufferSize' = W64 32768

/-- **The endpoint of a parsed target** (`resolver.Target.Endpoint`, `resolver.go:279-293`): the URL's
path, or its opaque part when the path is empty, less a leading `/`. -/
def targetEndpoint (pt : Target) : GoString :=
  strings.trimPrefix (if pt.URL'.Path' = [] then pt.URL'.Opaque' else pt.URL'.Path') go!"/"

/-- **The connection dials with no proxy** (persistent; #102, 2026-12-25): one of the three Go facts under which
grpc-go never sends the connection's bytes through an HTTP proxy, for its options `d` and its parsed target `pt`:
* `d.useProxy` is `false` (`WithNoProxy()`; `resolver_wrapper.go`: the target's own resolver, no delegating one);
* the target's endpoint is a numeric loopback literal (`netAddrLit`), which `http.ProxyFromEnvironment` never
  proxies (`httpproxy/proxy.go`, `useProxy`);
* no proxy variable is set in the environment the process starts with (`http.noProxyEnv`).
grpc-go decides once for each resolver it builds, from the target's endpoint and not from the addresses the resolver
reports (`internal/resolver/delegatingresolver`), and the target, the options and the environment never change, so
this holds of every dial of the connection: the first, a reconnection, one after idleness, one to an address the
resolver reports later. -/
def grpcConnDirect (d : dialOptions) (pt : Target) : IProp GF :=
  iprop(⌜d.useProxy' = false⌝ ∨ ⌜netAddrLit (targetEndpoint pt) = true⌝ ∨ http.noProxyEnv (hG := hG))

instance grpcConnDirect_persistent (d : dialOptions) (pt : Target) :
    Persistent (grpcConnDirect (GF := GF) d pt) := by
  unfold grpcConnDirect; infer_instance

/-- **A dial target whose address is a numeric loopback literal** (pure; #102, 2026-12-25): the literal itself
(`127.0.0.1:2379`), or `scheme://host/a` with the literal `a` as its whole path (`passthrough:///127.0.0.1:2379`,
etcd's `etcd-endpoints://0x1/127.0.0.1:2379`). grpc's endpoint of such a target is the literal, which Go never
proxies. The whole path: in `s://h/x/127.0.0.1:1` the endpoint is `x/127.0.0.1:1`, no loopback address. -/
def dialLoopback (target : GoString) : Prop :=
  ∃ a : GoString, netAddrLit a = true ∧
    (target = a ∨ ∃ s h : GoString, grpcSchemeOk s ∧ (∀ b ∈ h, grpcHostByteOk b) ∧
      target = s ++ go!"://" ++ h ++ go!"/" ++ a)

/-- **A dial to `target` with the options `ds` uses no proxy** (persistent; #102, 2026-12-25; what `NewClient`,
`DialContext` and `Dial` take, and the connection keeps, `grpcConnDirect`): `WithNoProxy()` is among the options, or
the target's address is a numeric loopback literal, or the process starts with no proxy variable set. Without one of
them grpc-go sends `CONNECT` to the proxy the environment names, which may be any address, also one that serves gRPC
(`examples/stdlib/servelis`, `TestProxyIsOtherPort`); then `grpcCliPI_first` would be false. -/
def grpcDialDirect (ds : List GrpcDialOpt) (target : GoString) : IProp GF :=
  iprop(⌜GrpcDialOpt.noProxy ∈ ds⌝ ∨ ⌜dialLoopback target⌝ ∨ http.noProxyEnv (hG := hG))

instance grpcDialDirect_persistent (ds : List GrpcDialOpt) (target : GoString) :
    Persistent (grpcDialDirect (GF := GF) ds target) := by
  unfold grpcDialDirect; infer_instance

/-- More options keep a direct dial direct. -/
theorem grpcDialDirect_append (ds ds' : List GrpcDialOpt) (target : GoString) :
    grpcDialDirect (GF := GF) ds target ⊢ grpcDialDirect (ds' ++ ds) target := by
  unfold grpcDialDirect
  iintro (%h | H)
  · ileft; ipureintro; exact List.mem_append_right _ h
  · iright; iexact H

/-- **The client connection `conn` at the names `γ`** (persistent): the fields `NewClient` writes and
nothing writes after (`↦□`: the target, of which the pin holds the rest, the parsed target, the
authority, the options, the resolver builder, the context and its cancel function, the state manager,
the keepalive parameters); the options' unary chain (`ics`, at most one), call options (`dopts`) and
per-RPC credentials (`pcs`: with one, `pc`, its contract `Q` for `Ok`, saved at `γ.creds` as a
predicate of the credentials' code, `credsYieldRaw`; with more, the contract of each, 2026-12-22, ledger: until
then nothing, so the axioms on a connection covered credentials that panic); the pin (`grpcConnPin`); the builder's contract
at the parsed target with its state `S` (`connBuilderOk`); the state manager (`csMgrOk`); `cc.idleMu`
(`connIdleInv`), `cc.mu` (`connMuInv`) and `cc.lceMu` (the last connection error); the dial facts
(`connDialFactsOk`: insecure transport credentials, no bundle, dialer, stats handler or compressor, grpc's
default buffer sizes),
the context with its cancel function (`connCtxOk`), and grpc's package initialization (`isPkgInit`, which
`NewClient` takes: the connection's methods call the package's functions and `sync`'s; #81 group D stage 2,
2026-12-03, ledger), that grpc's `EnableTracing` is `false` for good (`tracingOff`: every call attempt reads it, `stream.go:579`; #102, 2026-12-25,
ledger), and that the connection uses no proxy (`grpcConnDirect`; #102, 2026-12-25).

Known limits (#81 group D, 2026-12-03, r12's caveats 2 and 5, for group C's proofs): (2) a resolver
wrapper's `resolver` field is held only by `cc.idleMu`'s invariant and only for the current wrapper
(`connIdleInv`), so `ccResolverWrapper.resolveNow` (`model_clientconn.go:144-153`), which reads
`ccr.resolver` under `cc.idleMu` for a wrapper `getTransportConn` read earlier, has no points-to for
it once `Close` or idling replaced the wrapper: its proof needs the retired wrappers' fields kept in
`connIdleInv` (each closed); (5) `cc.mu`'s reader tokens are a stock in a persistent invariant
(`connMuInv`, `grpcConnRdN`) that any holder of `grpcConn` can open and drain, so nothing bounds the
readers: only `GetMethodConfig` (`clientconn.go:605`) read-locks `cc.mu`, and its proof must take a
token per reader from a bounded owner instead (`notes/bounds-plan.md`). -/
def grpcConnCore (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) : IProp GF :=
  iprop(∃ (t : GoString) (pt : Target) (au : GoString) (d : dialOptions) (rb : GoInterface)
      (ctx : GoInterface) (cancel : GoFunc) (csm : Loc)
      (kp : google_golang_org.grpc.keepalive.ClientParameters) (pcs : List GoInterface)
      (S : IProp GF),
    structFieldRef ClientConn go!"target" conn ↦□ t ∗
    structFieldRef ClientConn go!"parsedTarget" conn ↦□ pt ∗
    structFieldRef ClientConn go!"authority" conn ↦□ au ∗
    structFieldRef ClientConn go!"dopts" conn ↦□ d ∗
    structFieldRef ClientConn go!"resolverBuilder" conn ↦□ rb ∗
    structFieldRef ClientConn go!"ctx" conn ↦□ ctx ∗
    structFieldRef ClientConn go!"cancel" conn ↦□ cancel ∗
    structFieldRef ClientConn go!"csMgr" conn ↦□ csm ∗
    structFieldRef ClientConn go!"keepaliveParams" conn ↦□ kp ∗
    ⌜ics.length ≤ 1 ∧ d.unaryInt' = unaryIntOf ics ∧ connDialFactsOk d⌝ ∗ d.callOptions' ↦*□ dopts ∗
    d.copts'.PerRPCCredentials' ↦*□ pcs ∗
    (⌜pcs = []⌝ ∨
      (∃ (pc : GoInterface) (Q : GrpcMd → IProp GF), ⌜pcs = [pc]⌝ ∗ perRPCCredsOk pc Ok Q ∗
        savedPredOwn γ.creds DFrac.discard (fun c => Q (credsMdOf c))) ∨
      (⌜2 ≤ pcs.length⌝ ∗ ∃ Q : GrpcMd → IProp GF, [∗list] pc ∈ pcs, perRPCCredsOk pc Ok Q)) ∗
    grpcConnPin conn γ ∗ connBuilderOk rb pt addrs S ∗ csMgrOk csm ∗
    (∃ γm, sync.isMutex γm (structFieldRef ClientConn go!"idleMu" conn) (connIdleInv conn γ addrs S)) ∗
    connMuInv conn γ addrs ∗
    (∃ γm, sync.isMutex γm (structFieldRef ClientConn go!"lceMu" conn)
      iprop(∃ e : GoInterface, structFieldRef ClientConn go!"lastConnectionError" conn ↦ e)) ∗
    connCtxOk ctx cancel ∗ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc ∗ tracingOff ∗
    grpcConnDirect d pt)

instance grpcConnPin_persistent (conn : Loc) (γ : GrpcConnNames) :
    Persistent (grpcConnPin (GF := GF) conn γ) := by
  unfold grpcConnPin; infer_instance

instance connBuilderOk_persistent (rb : GoInterface) (pt : Target) (addrs : List GoString)
    (S : IProp GF) : Persistent (connBuilderOk (GF := GF) rb pt addrs S) := by
  unfold connBuilderOk; infer_instance

instance csMgrOk_persistent (csm : Loc) : Persistent (csMgrOk (GF := GF) csm) := by
  unfold csMgrOk; infer_instance

instance ccrOk_persistent (ccr conn : Loc) (addrs : List GoString) :
    Persistent (ccrOk (GF := GF) ccr conn addrs) := by
  unfold ccrOk; infer_instance

instance connMuInv_persistent (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString) :
    Persistent (connMuInv (GF := GF) conn γ addrs) := by
  unfold connMuInv; infer_instance

instance grpcConnCore_persistent (conn : Loc) (γ : GrpcConnNames) (addrs : List GoString)
    (ics : List GoFunc) (dopts : List GoInterface) (Ok : IProp GF → Prop) :
    Persistent (grpcConnCore (GF := GF) conn γ addrs ics dopts Ok) := by
  unfold grpcConnCore
  constructor
  iintro ⟨%t, %pt, %au, %d, %rb, %ctx, %cancel, %csm, %kp, %pcs, %S, #H1, #H2, #H3, #H4, #H5, #H6,
    #H7, #H8, #H9, %Hi, #H10, #H11, #H12, #H13, #H14, #H15, #H16, #H17, #H18, #H19, #H20,
    #H21, #H22⟩
  imodintro
  iexists t, pt, au, d, rb, ctx, cancel, csm, kp, pcs, S
  iframe #
  ipureintro; exact Hi

/-- **The client's connection `conn` reaches the servers at `addrs`, with the unary interceptors
`ics` and the default call options `dopts`** (persistent; #81 group D, 2026-12-03: a definition,
until then an axiom of `InvGrpcBase.lean`, whose docstring describes what a client reads of it): the
connection at some names (`grpcConnCore`), released by `NewClient` (`γ.fresh` discarded). -/
def grpcConn (conn : Loc) (addrs : List GoString) (ics : List GoFunc) (dopts : List GoInterface)
    (Ok : IProp GF → Prop) : IProp GF :=
  iprop(∃ γ : GrpcConnNames, grpcConnCore conn γ addrs ics dopts Ok ∗
    dghostVar γ.fresh DFrac.discard ())

instance grpcConn_persistent (conn : Loc) (addrs : List GoString) (ics : List GoFunc)
    (dopts : List GoInterface) (Ok : IProp GF → Prop) :
    Persistent (grpcConn (GF := GF) conn addrs ics dopts Ok) := by
  unfold grpcConn; infer_instance

/-- **The connection `conn` is `NewClient`'s, not handed out yet** (exclusive; #81 group D,
2026-12-03, a definition; until then an opaque): the connection at some names (`grpcConnCore`) with
`NewClient`'s token whole (`γ.fresh` at `own 1`), which `cc.mu`'s closed state excludes (it holds the
token discarded), so the connection is open; and, if `noErr`, its resolver builder is grpc's
`passthrough` builder (a `*passthroughBuilder`) and its parsed target's endpoint is not empty and among
`addrs` (#81 group D stage 2, ledger: the passthrough resolver reports it to the wrapper, whose addresses are
`addrs`'), so that `exitIdleMode`'s `Build` returns no error. The connection's addresses `addrs` are a
parameter (#81's F1, 2026-12-04, ledger; until then hidden): `exitIdleMode` asks of them that they admit
the client preface (`ccDialOk`), which the model's eager dial writes. Not persistent: `NewClient`'s release turns the token into
the discarded one `grpcConn` holds (an update, #81 7368216112: as a plain wand to persistent facts the
release gave no exclusivity). -/
def grpcConnFresh (conn : Loc) (addrs : List GoString) (noErr : Prop) : IProp GF :=
  iprop(∃ (γ : GrpcConnNames) (ics : List GoFunc)
      (dopts : List GoInterface) (Ok : IProp GF → Prop),
    grpcConnCore conn γ addrs ics dopts Ok ∗ dghostVar γ.fresh (DFrac.own 1) () ∗
    □ (⌜noErr⌝ -∗ ∃ (p : Loc) (pt : Target),
      structFieldRef ClientConn go!"resolverBuilder" conn ↦□
        interface.mkOk (go.GoType.PointerType
          google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder.ty) #p ∗
      structFieldRef ClientConn go!"parsedTarget" conn ↦□ pt ∗ ⌜targetEndpoint pt ≠ []⌝ ∗
      ⌜targetEndpoint pt ∈ addrs⌝))

/-- No-proxy options set no resolver: a dial with them is `NewClient`'s if the dial without them is. -/
theorem dialOk_noProxy (ds : List GrpcDialOpt) (rb : GoInterface) (n : Nat) :
    dialOk ds rb → dialOk (ds ++ List.replicate n .noProxy) rb := by
  intro ⟨h2, h3⟩
  refine ⟨fun rbs h => h2 rbs ?_, List.mem_append_left _ h3⟩
  rcases List.mem_append.1 h with h | h
  · exact h
  · exact absurd (List.eq_of_mem_replicate h) (by simp)

/-- No-proxy options set no stream interceptor. -/
theorem streamIcOf_noProxy (ds : List GrpcDialOpt) (n : Nat) :
    streamIcOf (ds ++ List.replicate n .noProxy) = streamIcOf ds := by
  unfold streamIcOf
  have h : (List.replicate n GrpcDialOpt.noProxy).filterMap GrpcDialOpt.streamOf = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, List.filterMap_cons, GrpcDialOpt.streamOf, ih]
  simp [List.filterMap_append, h]

/-- **The options `DialContext` prepends** (`withDefaultScheme("passthrough")`,
`WithLocalDNSResolution()`). -/
def dialContextPrefix : List GrpcDialOpt := [.defaultScheme go!"passthrough", .localDNS]

theorem credsOfDial_dialContextPrefix (ds : List GrpcDialOpt) :
    credsOfDial (dialContextPrefix ++ ds) = credsOfDial ds := by
  simp [dialContextPrefix, GrpcDialOpt.credsOf]

theorem unaryIcsOf_dialContextPrefix (ds : List GrpcDialOpt) :
    unaryIcsOf (dialContextPrefix ++ ds) = unaryIcsOf ds := by
  simp [unaryIcsOf, dialContextPrefix, List.filterMap_cons, GrpcDialOpt.unaryOf]

theorem connOptsOf_dialContextPrefix (ds : List GrpcDialOpt) :
    connOptsOf (dialContextPrefix ++ ds) = connOptsOf ds := by
  unfold connOptsOf
  rw [unaryIcsOf_dialContextPrefix, credsOfDial_dialContextPrefix]
  simp [streamIcOf, dialContextPrefix, List.filterMap_cons, GrpcDialOpt.streamOf]

/-- **`DialContext`'s dial makes no error** (`dialNoErr` of the prefixed options), for options with
no resolver and no default scheme of their own, insecure credentials and no per-RPC credentials, and
a target of `passthroughByteOk` bytes with a leading digit. -/
theorem dialNoErr_dialContextPrefix (ds : List GrpcDialOpt) (target : GoString)
    (hres : ∀ rbs, GrpcDialOpt.resolvers rbs ∉ ds) (hsch : ∀ s, GrpcDialOpt.defaultScheme s ∉ ds)
    (hins : dialInsecure ds) (hcreds : credsOfDial ds = [])
    (hbytes : ∀ b ∈ target, passthroughByteOk b)
    (hdig : ∃ (b : w8) (rest : GoString), target = b :: rest ∧ 48 ≤ b.toNat ∧ b.toNat ≤ 57) :
    dialNoErr (dialContextPrefix ++ ds) target ∧
      dialDefaultPassthrough (dialContextPrefix ++ ds) target [target] := by
  have hnone : ds.filterMap GrpcDialOpt.schemeOf = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro d hd
    cases d with
    | defaultScheme s => exact absurd hd (hsch s)
    | _ => rfl
  have hdp : dialDefaultPassthrough (dialContextPrefix ++ ds) target [target] := by
    refine ⟨?_, ?_, hbytes, hdig, rfl⟩
    · intro rbs h
      simp [dialContextPrefix] at h
      exact hres rbs h
    · simp [dialContextPrefix, List.filterMap_cons, GrpcDialOpt.schemeOf, hnone]
  refine ⟨⟨?_, ?_, [target], Or.inr hdp⟩, hdp⟩
  · unfold dialInsecure at hins ⊢
    simpa [dialContextPrefix, List.filterMap_cons, GrpcDialOpt.credsSetOf] using hins
  · rw [credsOfDial_dialContextPrefix, hcreds]

end defs3

section noProxyOpts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The slice `sl` of `WithNoProxy()`'s options, read-only** (persistent; none or more): the
dial options a configuration of `clientv3.New` may carry (`clientCfgOk`). -/
def noProxyOptsAt (sl : GoSlice) (n : Nat) : IProp GF :=
  dialOptsAt sl (List.replicate n .noProxy)

instance noProxyOptsAt_persistent (sl : GoSlice) (n : Nat) :
    Persistent (noProxyOptsAt (GF := GF) sl n) := by
  unfold noProxyOptsAt; infer_instance

/-- The nil slice holds no option. -/
theorem noProxyOptsAt_nil : ⊢ noProxyOptsAt (GF := GF) slice.nil 0 := by
  unfold noProxyOptsAt dialOptsAt
  iexists ([] : List GoInterface)
  isplitl
  · iapply ownSlice_nil
  · simp only [List.replicate_zero]
    iapply BigSepL2.bigSepL2_nil.2
    itrivial

end noProxyOpts

end EtcdGrove
end Perennial
