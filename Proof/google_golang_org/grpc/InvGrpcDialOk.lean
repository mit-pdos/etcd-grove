/-
**What the model's eager dials need** (#81's F1, 2026-12-04; `notes/grpc-model-eager-dial.md`): since the
grpc model connects to each address its resolver reports at once, with no RPC (`ccResolverWrapper.eagerDial`,
`models/grpc/model_clientconn.go`, as grpc-go's pick_first `SubConn.Connect()`), every such address's
dialers' protocol must admit the client preface that `dialAddr` writes (`ccDialOk`), and the wrapper's
goroutines need the connection's facts (`ccrDialOk`). And the one trusted law that lets a caller holding
only `grpcAddrAt a Svc` (whose dialers' protocol is the opaque `grpcCliPI Svc`) discharge it:
`grpcCliPI_preface` (an axiom), through `grpcAddrAt_dialOk`. And its converse for a server, `grpcCliPI_first`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcWire
public import Proof.google_golang_org.grpc.InvDial
import all Proof.google_golang_org.grpc.InvGrpcWire

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net

section law
variable [GooseExts] {GF : BundledGFunctors}

/-- **grpc's client protocol admits the client preface** (trust boundary, #81's F1, option (a) of its design,
approved by coordinator-E, #81 7397069790; reviewed: r21, `notes/axiom-review/grpc-clipi-preface.md`, sound with
caveats). `grpcCliPI Svc` (`InvGrpcWire.lean`) is opaque, as the S2 interface's stand-in for what grpc's
transport writes on a connection to an address serving `Svc`; this law says that HTTP/2's client preface
(`clientPrefaceBytes`) is within it on any connection. Since the net library's writers need only that what
they have written be a prefix of what the protocol admits (`protoPrefix`), it permits writing **any prefix of
the preface**, from nothing up to its 24 bytes, and nothing longer (`grpcCliPI_first`, below, gives no right to write).
Justification: it is true of the intended reading `grpcCliP Svc` (`InvGrpcCallLib.lean`, whose first disjunct
is `W <+: clientPrefaceBytes`; `grpcCliP_preface` is proved), which `grpcCliPI` is to be replaced by once
`Invoke` and `Serve` are proved over the model; grpc-go v1.84.0's client writes exactly these 24 bytes first on
every connection (`internal/transport/http2_client.go:431`), as the model's `dialAddr` does, and a write that
fails part-way leaves a strict prefix. The server side: grpc-go's server and the model's handle a connection
that carries a prefix of the preface and nothing more: on the whole preface it writes its SETTINGS and waits
for a frame, then sees the close; on a strict prefix `readPreface` fails (`io.ErrUnexpectedEOF`, or a read
error) and the connection is closed, with no handler run; so `Server.Serve`'s axiom over
`grpcSrvPI`/`grpcCliPI` is unaffected (r21's table; Go: r21's preface tests, run against grpc-go and the
model). -/
axiom grpcCliPI_preface (Svc : GrpcSvc GF) (cn : Nat) : ⊢ grpcCliPI Svc cn clientPrefaceBytes

/-- **Whatever is sent to a gRPC address starts with the client preface** (trust boundary; #102, 2026-12-25, design (c);
approved by coordinator-E, #102 8069835182: "yes to 1–3 and the 78 rows", where 1 is "The `grpcConnCore` no-proxy condition,
with no escape, and `grpcCliPI_first`: this closes the model gap rather than parking it"). The converse of
`grpcCliPI_preface`: bytes `W` that `grpcCliPI Svc` admits on a connection are a prefix of HTTP/2's 24-byte client preface, or start with it. It is what lets a port that serves gRPC and HTTP/1 through
`cmux` conclude that `Match(HTTP1())` gets no connection (`cmux.sentOk`, `cmux.prefaceOk`).
Why it is true: `grpcCliPI` stands for what is written on connections to addresses that serve gRPC, and in the closed
world each way to write there starts with the preface, or writes nothing:
1. **A grpc client connection** (`Invoke`, `NewStream`, and the dial at once, `dialAddr`, on every attempt, also after a
   reconnection, an idle period or an address update). grpc-go v1.84.0's transport writes the preface before anything else
   (`internal/transport/http2_client.go`, `NewHTTP2Client`), **if it is connected to the address itself**. Behind a proxy it first sends
   `CONNECT` to the proxy, and the proxy named by the environment may be any address, also a gRPC one. So `NewClient`,
   `DialContext` and `Dial` take `grpcDialDirect` and the connection keeps `grpcConnDirect` (`InvDial.lean`): `WithNoProxy()`,
   or a loopback target, or no proxy variable in the environment the process started with. There is no other way to
   make a `ClientConn` with a spec, and no option with a spec sets a dialer or a transport credential that writes first.
2. **clientv3**: it dials through `NewClient` only (`client.go`, `Client.dial`), and passes on the caller's options (`clientDirect`, `InvClientNew.lean`).
   k8s's `CheckClient` (`defaultFeatureSupportChecker.CheckClient.implOk`) dials each endpoint anew through `Client.Dial`: its premise
   `checkClientOk` has `clientDialsDirect` (no proxy and no TLS).
3. **Raw net code** that holds `ccDialOk a`, or `grpcAddrAt a Svc` through `grpcAddrAt_dialOk` or `grpcAddrAt_lisAddrProto`
   (which names the protocols): the only law that permits a write is `grpcCliPI_preface`, so it can write only a prefix of the preface. `net.Dial` uses no proxy.
4. **A bridge** (`third_party/bridge`) copies what its own client writes; that client is a grpc connection, or raw net code
   (point 3), which writes a prefix of the preface.
5. **net/http's clients**, for which this law rests on their own specs: a client whose proxy is `a` would write `GET http://…` or
   `CONNECT` to `a`, and one sent to `a` itself `GET /…`. Each spec or axiom that sends a request asks for `httpProtoAt` of the address,
   or for its two parts (its protocol is HTTP, and this process uses no proxy for it), itself or inside a server's predicates. That excludes both.
   (The contract `promoteHTTPOk` does not ask for it; nothing supplies that contract.)
   And none follows a redirect: a followed `Location` can name a gRPC address, where the client would write `GET /…`, with no `httpProtoAt` of it.
   So **a new spec that sends an HTTP request must take `httpProtoAt` and must not follow redirects** (`http.redirLastOk`, or `RoundTrip`), unless
   it has `httpProtoAt` of every target it follows; the senders are listed in `notes/axiom-review/http-reqat-no-query.md`. etcd has one client that
   follows them, `server/etcdmain/grpc_proxy.go:630`; it has no spec. One that makes a gRPC connection must take `grpcDialDirect`.
So it rests on three things: `Fs.EnvIs` in `http.noProxyEnv` (the environment is there and names no proxy; it cannot be had for free);
`httpProtoAt`, or its parts, in every spec that sends an HTTP request, the prober's included (`rafthttp.addPeerToProber`); and no such spec
following a redirect.
The environment: `noProxyEnv` speaks of the initial one; `os.Setenv`, `Unsetenv` and `Clearenv` have neither model nor spec.
It is true of the intended reading `grpcCliP Svc` (`grpcCliP_first`, `InvGrpcCallLib.lean`), which also meets
`grpcCliPI_preface` (`grpcCliP_preface`), so the two laws are consistent. -/
axiom grpcCliPI_first (Svc : GrpcSvc GF) (cn : Nat) (W : List w8) :
    grpcCliPI Svc cn W ⊢ ⌜W <+: clientPrefaceBytes ∨ clientPrefaceBytes <+: W⌝

end law

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-- **The address `a` admits a gRPC client's preface** (persistent): its protocols (`addrProto`) let its
dialers write HTTP/2's client preface (`clientPrefaceBytes`) on any connection. What the model's eager
dial to `a` (`dialAddr`) writes before anything else; `grpcCliP_preface` for gRPC's client protocol. -/
def ccDialOk (a : GoString) : IProp GF :=
  iprop(∃ Pc Ps : Proto GF, addrProto (Gg := hG.goose_globalGS) a Pc Ps ∗
    □ ∀ cn, Pc cn clientPrefaceBytes)

instance ccDialOk_persistent (a : GoString) : Persistent (ccDialOk (GF := GF) a) := by
  unfold ccDialOk; infer_instance

/-- **The facts the eager dials of the connection `conn`'s resolver wrapper need** (persistent): the
connection at some names (`grpcConnCore`, of the wrapper's addresses `addrs`) and every address among
`addrs` admitting the client preface (`ccDialOk`). -/
def ccrDialOk (conn : Loc) (addrs : List GoString) : IProp GF :=
  iprop(∃ (γ : GrpcConnNames) (ics : List GoFunc) (dopts : List GoInterface) (Ok : IProp GF → Prop),
    grpcConnCore conn γ addrs ics dopts Ok ∗ [∗list] a ∈ addrs, ccDialOk a)

instance ccrDialOk_persistent (conn : Loc) (addrs : List GoString) :
    Persistent (ccrDialOk (GF := GF) conn addrs) := by
  unfold ccrDialOk; infer_instance

/-- An address among `addrs` admits the preface. -/
theorem ccDialOk_of_mem (addrs : List GoString) (a : GoString) (h : a ∈ addrs) :
    ([∗list] x ∈ addrs, ccDialOk (GF := GF) x) ⊢ ccDialOk a := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
  exact BigSepL.bigSepL_lookup (Φ := fun _ x => ccDialOk (GF := GF) x) hi

end defs

section addrLaw
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [π : NetProtoGS] [σ : NetSlotGS]

/-- **An address serving gRPC admits the client preface** (#81's F1; permitted by the W5 owner, #84
7398071880, as a law over `InvGrpcWire`'s sealed `grpcAddrAt`, proved here through `import all` without
editing that module): its dialers' protocol is the opaque `grpcCliPI Svc`, which admits the preface by the
trusted law `grpcCliPI_preface`. **W5 must re-prove it** when the opaques `grpcCliPI`/`grpcSrvPI` are
replaced by `grpcCliP`/`grpcSrvP` (from `grpcCliP_preface` then; listed in W5's plan §6).
What it exposes (r21, `notes/axiom-review/grpc-clipi-preface.md`, caveat 2): `ccDialOk a` holds the address's
`addrProto` (its protocols existential), so a raw program may now also **dial** a gRPC address and **read**
from it (learning nothing of the bytes: `grpcSrvPI` has no law) and **accept** connections there as an acceptor
that can write nothing (the same reason), as well as write a prefix of the preface. `grpcAddrAt_lisAddrProto`
(`InvGrpcListenOk.lean`) names the protocols. No law of `grpcCliPI` permits more than a prefix of the preface, so a
raw dialer is grpc's client cut short and a silent acceptor a server that stopped. An acceptor learns of the bytes
it reads what `grpcCliPI_first` says. -/
theorem grpcAddrAt_dialOk (a : GoString) (Svc : GrpcSvc GF) :
    grpcAddrAt (Gg := hG.goose_globalGS) a Svc ⊢ ccDialOk a := by
  unfold grpcAddrAt ccDialOk
  iintro ⟨#Hap, -⟩
  iexists grpcCliPI Svc, grpcSrvPI Svc
  iframe Hap
  iintro !> %cn
  iapply grpcCliPI_preface

end addrLaw

end EtcdGrove
end Perennial
