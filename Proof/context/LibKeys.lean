/-
**What a context answers at the libraries' own keys** (premise-fixes-7, part A, 2026-11-11; the
Scope's A.2, decisions D4 and D5). Lean-first.

Several trust-boundary specs read a context's `Value` at a key of a library's own unexported type:
grpc's `metadata` (`mdIncomingKey{}`, `mdOutgoingKey{}`), grpc's `peer` (`peerKey{}`), otel's
`trace` (`currentSpanKey`). `context.isContext` says nothing of `Value` at those keys (its `#HValue`
covers only `&cancelCtxKey`), so a context of the program's own whose `Value` panics, or answers a
value the library then misuses, refuted them (`examples/premisefix/ctxvalue`, `TestBadContextPanics`
and `TestContradictions`).

* `context.valueAt ctx k R` (persistent): `ctx.Value(k)` returns, from any goroutine, a value
  satisfying the pure `R` (the pattern of `context.startTimeOk`; pure, so that Perennial's
  `ctxValue` laws and `WithValue`'s `Value` wand carry it).
* The results the libraries accept (`trace.spanRes`; at grpc's outgoing key `metadata.outgoingHeld`,
  an `IProp` since errdesc stage 1; at `peerKey{}` `peer.peerHeld`, an `IProp` since #81 S2): a value of
  another type than the library stores (nothing to misuse: the library's type assertion fails), or one
  the library made (the opaque, trusted predicate `trace.otelSpan`; `metadata.builtRawMDRaw`, a
  definition over the `rawMD`'s contents since 2026-11-23; a frozen `*Peer` grpc's server made,
  since 2026-12-02; D4: only the owning package can store a value under its
  unexported key).
* (perheap step 0, 2026-11-18; `notes/perheap-scope.md` §2) **The incoming metadata as a per-heap
  relation**: `metadata.ctxInMD ctx md` (persistent), "`ctx`'s incoming metadata is `md`", over
  Perennial's chain (`context.ctxValue`) at `mdIncomingKey{}`: the value there is not an `MD` and
  `md = none`, or it is an `MD` grpc's transport made holding `f` (the leaf
  `metadata.transportMDRaw`, a read-only map since 2026-12-02) and `md = some f`. No law concludes a pure fact from it (no
  agreement of two `md`s for one context: the Scope's §5); the chain laws carry it
  (`LibKeysChain.lean`). `metadata.incomingCtxOk ctx := ∃ md, ctxInMD ctx md`.
* `context.libCtxOk ctx`: the four facts, what callers carry.

Producers (proved): a context with Perennial's `ctxValue` at the keys (`libCtxOk_of_ctxValueNil`),
hence `Background()`, `TODO()` and their children by `WithCancel` and the deadline constructors
(`libCtxOk_background`, `libCtxOk_todo`, `libCtxOk_bgFrom`), a `WithValue` at another key type
(`libCtxOk_of_valueFromParent`), and contexts of a type `value()` does not
special-case answering `nil` at every key (`libCtxOk_of_nil`: k8s's `channelContext`). The k8s keys are in `Proof/k8s_io/apiserver/pkg/audit/CtxKeys.lean`.
-/
module

public import Perennial.Proof.context
public import Proof.go_opentelemetry_io.otel.trace.Defs
public import GeneratedProof.google_golang_org.grpc.metadata
public import GeneratedProof.google_golang_org.grpc.peer
public import Code.google_golang_org.grpc.credentials.insecure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

/-! ### The opaque "made by the library" predicates (TRUSTED; D4) -/

/-- (opaque; TRUSTED) **A span otel made, of a provider built from otel's own components**: the value
`trace.ContextWithSpan` stores under `currentSpanKey` for a span returned by otel's SDK tracer
(`sdk/trace` `tracer.Start`: a `*recordingSpan` or a `nonRecordingSpan`), by its no-op tracer
(`noopSpan`), or the `nonRecordingSpan` of `trace.ContextWithRemoteSpanContext` (otel v1.47.0
`trace/context.go`, `sdk/trace/tracer.go`, `trace/noop.go`): a `trace.Span` whose methods return
(`End`, `AddEvent`, `RecordError`, `SpanContext`, `IsRecording`, `TracerProvider`, ...: each of these
types' methods returns, `*recordingSpan`'s under its own mutex; k8s 7f-4 Revision 2 lists
`IsRecording`, which the no-op tracer's `Start` calls), and whose `TracerProvider()` is one of
otel's, whose `Tracer(...).Start` returns another such span.
(The narrowing of 2026-11-13, decided by etcd-grove-81; `notes/otelspan-narrow.md`) An SDK span's
provider (`sdktrace.NewTracerProvider`) is built from otel's own components only, because the SDK's
`Start` passes the caller's context to them (sdk/trace v1.47.0 `tracer.go`, `Start`, `newSpan`): its
sampler is `AlwaysSample`, `NeverSample`, `TraceIDRatioBased` or `ParentBased` over these (with any of
its four options over these; the default and the `OTEL_TRACES_SAMPLER`-configured samplers are among
them), its ID generator the default one (no `WithIDGenerator`), its span processors otel's Batch and
Simple ones (`WithBatcher`, `WithSyncer`, `NewBatchSpanProcessor`, `NewSimpleSpanProcessor`) over
exporters whose `ExportSpans` and `Shutdown` return (the Simple one exports inside `End`); and, when
the tracer was made with otel's observability metrics on (`OTEL_GO_X_OBSERVABILITY`), the global
`MeterProvider` is otel's default (none set) or its no-op one (`metric/noop`), never another, since
the SDK passes the span's start context to its instruments (`observ.Tracer`'s `SpanStarted`,
`SpanLive`, `SpanEnded`). These read no context key but otel's `currentSpanKey`
(`examples/premisefix/k8sctx/otelprovider_test.go`). That is what the programs here build:
kube-apiserver's `tracing.NewProvider` (k8s.io/component-base, `ParentBased(NeverSample` or
`TraceIDRatioBased)`, a Batch processor over the OTLP exporter; k8s.io/apiserver's `server/options`
sets the global `MeterProvider` to `metric/noop` at init) and etcd's (`server/embed/config_tracing.go`,
the same sampler, `WithBatcher` over the OTLP exporter; no `MeterProvider` set). A provider with a
sampler, ID generator or span processor of the program's own, which may read the context at a key of
its own (`TestOtelExcludedComponents`), makes no `otelSpan`. -/
opaque trace.otelSpan [GooseExts] : GoInterface → Prop

/-! ### grpc's outgoing metadata value, by its contents (phase 7 S2 core, 2026-11-23)

Until 2026-11-23 `metadata.builtRawMDRaw v f` was an opaque, trusted `IProp` with no law (errdesc stage 1,
2026-11-20). It is now defined by what grpc's transport and `FromOutgoingContext` read of the value
(`notes/phase7-plan.md` §0a, part 7; the change in `notes/specs-only/ledger.md`): a `rawMD` whose map has
the values `M`, lower-case keys, and whose `added` rows are `rows`, all read-only, each row of even length
with lower-case keys, and `f` its merged view (`rawView M rows`: a key's map values, then its rows' values
in order, as `FromOutgoingContext` merges them, `metadata.go:331-361`). -/

namespace metadata

/-- A row's pairs (`k1, v1, k2, v2, ...`). -/
def rowPairs : List GoString → List (GoString × GoString)
  | k :: v :: rest => (k, v) :: rowPairs rest
  | _ => []

/-- The rows' values at the key `k`, in order. -/
def rowsVals (rows : List (List GoString)) (k : GoString) : List GoString :=
  (rows.flatMap rowPairs).filterMap fun p => if p.1 = k then some p.2 else none

/-- **The merged view of a `rawMD`** (`FromOutgoingContext`'s result): a key of the map or of a row has
its map values (if any), then its rows' values. -/
def rawView (M : GMap GoString (List GoString)) (rows : List (List GoString)) :
    GoString → Option (List GoString) :=
  fun k => if (M !! k).isSome ∨ k ∈ (rows.flatMap rowPairs).map Prod.fst then
    some ((M !! k).getD [] ++ rowsVals rows k) else none

/-- An ASCII word with no upper-case letter (`strings.lowerWord`). -/
def rawKeyLower (k : GoString) : Prop := ∀ b ∈ k, b < W8 128 ∧ ¬ (W8 65 ≤ b ∧ b ≤ W8 90)

/-- The pure side of a `rawMD`'s contents: the map's keys and the rows' keys lower case, every row of
even length. -/
def rawOk (M : GMap GoString (List GoString)) (rows : List (List GoString)) : Prop :=
  (∀ k, (M !! k).isSome → rawKeyLower k) ∧
    ∀ row ∈ rows, row.length % 2 = 0 ∧
      ∀ (i : Nat) (h : i < row.length), i % 2 = 0 → rawKeyLower row[i]

end metadata

/-- **The value `v` is a `rawMD` with the map values `M` and the rows `rows`** (persistent): its map
(`nil` and empty, or read-only, `ms`) has `M`'s keys, each key's slice read-only at `M`'s values; its
`added` slice is read-only at the rows' slices, each read-only at its row; `rawOk M rows`; fewer rows than
`maxAddr` (#81, 2026-12-03, ledger: what `AppendToOutgoingContext`'s `len(md.added)+1` needs; a fresh `rawMD`
has none, and the `added` slice `AppendToOutgoingContext` makes is fully owned, hence bounded, when made). -/
def metadata.rawMDAt [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics] (v : GoInterface)
    (M : GMap GoString (List GoString)) (rows : List (List GoString)) : IProp GF :=
  iprop(□ ∃ (r : google_golang_org.grpc.metadata.rawMD)
      (ms : GMap GoString GoSlice) (rsl : List GoSlice),
    ⌜v = interface.mkOk google_golang_org.grpc.metadata.rawMD.ty #r⌝ ∗
    (⌜r.md' = null ∧ ms = ∅⌝ ∨ ownMap r.md' DFrac.discard ms) ∗
    ⌜∀ k, (M !! k).isSome = (ms !! k).isSome⌝ ∗
    ([∗map] k ↦ sl ∈ ms, sl ↦*□ ((M !! k).getD [])) ∗
    r.added' ↦*□ rsl ∗ ⌜rsl.length = rows.length⌝ ∗
    ([∗list] i ↦ sl ∈ rsl, sl ↦*□ (rows.getD i [])) ∗
    ⌜metadata.rawOk M rows⌝ ∗ ⌜(rows.length : Int) < maxAddr⌝)

/-- (TRUSTED in its producers only; a definition since 2026-11-23, until then an opaque with no law)
**A `rawMD` grpc's `metadata` made, with the outgoing metadata `f`**: the value
`metadata.NewOutgoingContext(ctx, md)` (`rawMD{md: md}`) or `AppendToOutgoingContext(ctx, kv...)`
(`rawMD{md: md.md, added: added}`, the pairs appended, each key lower-cased) stores under
`mdOutgoingKey{}` (grpc v1.84.0 `metadata/metadata.go`), never written after: a `rawMD` with some map
values `M` and rows `rows` (`rawMDAt`), whose `FromOutgoingContext` view is `f` (`rawView M rows`). Its
producers are the posts of grpc's names-only `metadata` functions and of etcd's names-only `withVersion`
and `WithRequireLeader` (trust-boundary axioms, which now claim these contents: every `MD` they pass to
`NewOutgoingContext` is built by `metadata.Pairs`/`MD.Set`/`FromOutgoingContext`, which lower-case its
keys, and is not written after). -/
def metadata.builtRawMDRaw [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics] (v : GoInterface)
    (f : GoString → Option (List GoString)) : IProp GF :=
  iprop(∃ (M : GMap GoString (List GoString)) (rows : List (List GoString)),
    metadata.rawMDAt v M rows ∗ ⌜f = metadata.rawView M rows⌝)

instance metadata.rawMDAt_persistent [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics] (v : GoInterface)
    (M : GMap GoString (List GoString)) (rows : List (List GoString)) :
    Persistent (metadata.rawMDAt (GF := GF) v M rows) := by
  unfold metadata.rawMDAt; infer_instance

instance metadata.builtRawMDRaw_persistent [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
    (v : GoInterface) (f : GoString → Option (List GoString)) :
    Persistent (metadata.builtRawMDRaw (GF := GF) v f) := by
  unfold metadata.builtRawMDRaw; infer_instance

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`ctx.Value(k)` returns a value satisfying the pure `R`** (persistent; from any goroutine). -/
def context.valueAt (ctx : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) : IProp GF :=
  iprop(□ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜R v⌝ -∗ Φ #v) -∗
    WP (App (Val #(methods ctx.ty go!"Value" ctx.v)) (Val #k)) {{ Φ }})

instance context.valueAt_persistent (ctx : GoInterfaceOk) (k : GoInterface)
    (R : GoInterface → Prop) : Persistent (context.valueAt (GF := GF) ctx k R) := by
  unfold context.valueAt; infer_instance

/-- grpc's `mdIncomingKey{}` as `ctx.Value` takes it (the empty struct, as `any`). -/
abbrev metadata.mdIncomingKeyAny : GoInterface :=
  interface.mkOk google_golang_org.grpc.metadata.mdIncomingKey.ty
    #(zero_val google_golang_org.grpc.metadata.mdIncomingKey)

/-- grpc's `mdOutgoingKey{}` as `ctx.Value` takes it. -/
abbrev metadata.mdOutgoingKeyAny : GoInterface :=
  interface.mkOk google_golang_org.grpc.metadata.mdOutgoingKey.ty
    #(zero_val google_golang_org.grpc.metadata.mdOutgoingKey)

/-- grpc's `peerKey{}` as `ctx.Value` takes it. -/
abbrev peer.peerKeyAny : GoInterface :=
  interface.mkOk google_golang_org.grpc.peer.peerKey.ty
    #(zero_val google_golang_org.grpc.peer.peerKey)

/-- **The value `v` at `mdOutgoingKey{}` holds the outgoing metadata `md`** (persistent; errdesc
stage 1, 2026-11-20: until then the pure `outgoingRes v`, over the opaque `Prop` `builtRawMD v`, and the
metadata the pure `outgoingOf ctx`): `v` is not a `rawMD` (`FromOutgoingContext`'s `, ok` assertion
fails) and `md = none`; or `v` is a `rawMD` grpc's `metadata` made with the view `f`
(`builtRawMDRaw`) and `md = some f`. What `FromOutgoingContext` accepts at the key. -/
def metadata.outgoingHeld (v : GoInterface) (md : Option (GoString → Option (List GoString))) :
    IProp GF :=
  iprop((⌜md = none ∧ ∀ vi : GoInterfaceOk, v = GoInterface.ok vi →
      vi.ty ≠ google_golang_org.grpc.metadata.rawMD.ty⌝) ∨
    ∃ f, ⌜md = some f⌝ ∗ □ metadata.builtRawMDRaw v f)

instance metadata.outgoingHeld_persistent (v : GoInterface)
    (md : Option (GoString → Option (List GoString))) :
    Persistent (metadata.outgoingHeld (GF := GF) v md) := by
  unfold metadata.outgoingHeld; infer_instance

/-- (TRUSTED in its producers only; #81 S2, 2026-12-02: until then the pure `peerRes v`, over the opaque,
trusted `Prop` `transportPeer v` with no law) **The value `v` at `peerKey{}` is what `peer.FromContext`'s
callers accept** (persistent): not a `*Peer` (`FromContext`'s `, ok` assertion fails); or a `*Peer`
grpc's server transport made, never written after: a non-nil `*peer.Peer` frozen read-only (`↦□`)
whose `Addr` and `LocalAddr` are non-nil `*net.TCPAddr` interfaces and whose `AuthInfo` is `nil` or
insecure's `info{CommonAuthInfo{NoSecurity}}` (the shape of the client's `grpcWrotePeer`,
`InvGrpcBase.lean`, with both addresses present; `HasExt netExt`, a fact of the program, is left to
the readers that call `TCPAddr.String`). What the model's server makes
(`models/grpc/model_transport.go`, `newServerTransport`: `&peer.Peer{Addr: conn.RemoteAddr(), LocalAddr:
conn.LocalAddr()}` over a `net.Conn` its listener accepted; `server.go`, `handleRawConn`: `st.peer.AuthInfo
= authInfo`, `nil` without server credentials, which `grpcSrvNew` excludes; `serveStreams`:
`peer.NewContext(ctx, st.Peer())`, nothing writing the peer after), as grpc-go v1.84.0's
(`internal/transport/http2_server.go`, `NewServerTransport`, `operateHeaders`). Being read-only, it is a
fact no code can invalidate. What keeps it true of the producers (r7 review,
`notes/axiom-review/grpc-s1-review.md`, caveats 1, 2, 4): the server has no `InTapHandle` (`stuck()` in
the model, `server.go:535-539`; in grpc-go a tap handle's returned context becomes the stream's, and
it can store any `*Peer`, e.g. `&peer.Peer{}` with a nil `Addr`) and no binary logging (stuck in the
model too); `Serve` only: grpc-go's `ServeHTTP` (stuck in the model) makes `Addr: strAddr(r.RemoteAddr)`,
not a `*TCPAddr`, and over TLS a `TLSInfo` `AuthInfo` (`handler_server.go:83-90`), which this definition
excludes; no server credentials (`grpcSrvNew`). It admits typed-nil `*TCPAddr` addresses and insecure's
`info`, which no producer makes: a consumer that needs `Addr` non-nil as a pointer, or a real address,
must strengthen it. -/
def peer.peerHeld (v : GoInterface) : IProp GF :=
  iprop(⌜∀ vi : GoInterfaceOk, v = GoInterface.ok vi →
      vi.ty ≠ go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty⌝ ∨
    ∃ (l : Loc) (pv : google_golang_org.grpc.peer.Peer) (a la : Loc),
      ⌜v = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.peer.Peer.ty) #l ∧
        pv.Addr' = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPAddr.ty) #a ∧
        pv.LocalAddr' = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPAddr.ty) #la ∧
        (pv.AuthInfo' = GoInterface.nil ∨
          pv.AuthInfo' = interface.mkOk google_golang_org.grpc.credentials.insecure.info.ty
            #(google_golang_org.grpc.credentials.insecure.info.mk
              (google_golang_org.grpc.credentials.CommonAuthInfo.mk (W64 1))))⌝ ∗
      l ↦□ pv)

instance peer.peerHeld_persistent (v : GoInterface) :
    Persistent (peer.peerHeld (GF := GF) v) := by
  unfold peer.peerHeld; infer_instance

/-- What `trace.SpanFromContext`'s callers accept at `currentSpanKey`: `nil` or otel's span. -/
def trace.spanRes (v : GoInterface) : Prop :=
  v = GoInterface.nil ∨ trace.otelSpan v

/-- The four keys, for the laws' side conditions. -/
abbrev context.libKeys : List GoInterface :=
  [metadata.mdIncomingKeyAny, metadata.mdOutgoingKeyAny, peer.peerKeyAny, trace.spanKeyVal]

end defs

/-! ### The incoming metadata, per heap (perheap step 0; `notes/perheap-scope.md` §2) -/

/-- **An `MD` grpc's server transport made, holding `f`** (persistent; a definition since 2026-12-02,
#81 S1: until then an opaque, trusted leaf with no law): `v` is a `metadata.MD` (a map, non-nil) frozen
read-only (`↦$□`, each key's slice `↦*□`) whose contents are `f`, every key lower case
(`rawKeyLower`) with at least one value. What the model's server transport makes
(`models/grpc/model_transport.go`, `operateHeaders`: `mdata[hf.Name] = append(mdata[hf.Name], v)` for
each header field, then `metadata.NewIncomingContext(s.ctx, mdata)`, nothing writing the map after),
as grpc-go v1.84.0's `Serve` transport (`internal/transport/http2_server.go`, `operateHeaders`; x/net's
framer refuses a head whose names are not lower case, r7 review) does. `ServeHTTP` is out of scope
(stuck in the model). Being read-only, it is a fact no code can invalidate: a program's own context
type can be handed the map by `Value` (`/shared/tmp/perheap/c1a/attack-fic.md`), but nothing can write
a discarded map. What keeps it true of the producers (r7 review, `notes/axiom-review/grpc-s1-review.md`,
caveats 1, 3): the server has no `InTapHandle` (`stuck()` in the model, `server.go:535-539`; in grpc-go
the tap handle gets `tap.Info{Header: mdata}`, the very map put in the context, and can write it: an
empty value list, an upper-case key) and no binary logging (stuck in the model too); the keys are lower
case only because grpc's client writes such heads (`headKeysLower`, carried by `grpcCliP`), the model's
server checking no name itself. -/
def metadata.transportMDRaw [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics] (v : GoInterface)
    (f : GoString → Option (List GoString)) : IProp GF :=
  iprop(□ ∃ (mp : Loc) (ms : GMap GoString GoSlice),
    ⌜v = interface.mkOk google_golang_org.grpc.metadata.MD.ty #mp⌝ ∗
    ownMap mp DFrac.discard ms ∗
    ⌜∀ k, (ms !! k).isSome = (f k).isSome⌝ ∗
    ([∗map] k ↦ sl ∈ ms, sl ↦*□ ((f k).getD [])) ∗
    ⌜∀ k vs, f k = some vs → metadata.rawKeyLower k ∧ vs ≠ []⌝)

instance metadata.transportMDRaw_persistent [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
    (v : GoInterface) (f : GoString → Option (List GoString)) :
    Persistent (metadata.transportMDRaw (GF := GF) v f) := by
  unfold metadata.transportMDRaw; infer_instance

section defsLC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The value `v` at `mdIncomingKey{}` holds the metadata `md`** (persistent): `v` is not an `MD`
(`FromIncomingContext`'s `, ok` assertion fails) and `md = none`; or `v` is an `MD` grpc's transport
made holding `f` (`transportMDRaw`) and `md = some f`, each key with at least one value. -/
def metadata.incomingHeld (v : GoInterface) (md : Option (GoString → Option (List GoString))) :
    IProp GF :=
  iprop((⌜md = none ∧ ∀ vi : GoInterfaceOk, v = GoInterface.ok vi →
      vi.ty ≠ google_golang_org.grpc.metadata.MD.ty⌝) ∨
    ∃ f, ⌜md = some f ∧ ∀ k vs, f k = some vs → vs ≠ []⌝ ∗ □ metadata.transportMDRaw v f)

instance metadata.incomingHeld_persistent (v : GoInterface)
    (md : Option (GoString → Option (List GoString))) :
    Persistent (metadata.incomingHeld (GF := GF) v md) := by
  unfold metadata.incomingHeld; infer_instance

/-- **`ctx`'s incoming metadata is `md`** (persistent, per heap): as Perennial's chain says
(`context.ctxValue`), `ctx.Value(mdIncomingKey{})` and `context.value(ctx, mdIncomingKey{})` return one
value `v`, which holds `md` (`incomingHeld`). SpecPlan's `ctxInMD`. -/
def metadata.ctxInMD (ctx : GoInterfaceOk) (md : Option (GoString → Option (List GoString))) :
    IProp GF :=
  iprop(∃ v : GoInterface,
    _root_.Perennial.context.ctxValue ctx metadata.mdIncomingKeyAny (· = v) ∗
    metadata.incomingHeld v md)

instance metadata.ctxInMD_persistent (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    Persistent (metadata.ctxInMD (GF := GF) ctx md) := by
  unfold metadata.ctxInMD; infer_instance

/-- **`ctx`'s incoming metadata is grpc's** (persistent): some `md` (`ctxInMD`). What `libCtxOk`
carries; a spec relating a context's metadata to something else takes the `md` as a parameter
(the Scope's Q14). -/
def metadata.incomingCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ md, metadata.ctxInMD ctx md)

instance metadata.incomingCtxOk_persistent (ctx : GoInterfaceOk) :
    Persistent (metadata.incomingCtxOk (GF := GF) ctx) := by
  unfold metadata.incomingCtxOk; infer_instance

/-- **`ctx`'s outgoing metadata is `md`** (persistent, per heap; errdesc stage 1, 2026-11-20: until then
the pure `metadata.outgoingOf ctx`): as Perennial's chain says (`context.ctxValue`),
`ctx.Value(mdOutgoingKey{})` and `context.value(ctx, mdOutgoingKey{})` return one value `v`, which
holds `md` (`outgoingHeld`: not a `rawMD` and `none`, or a `rawMD` grpc made with view `f` and
`some f`). SpecPlan's `outMD` (with `none` for no metadata). No law concludes a pure fact from it (no
agreement of two `md`s for one context); a spec that relates a context's metadata to something takes
the `md` as a parameter, with `outMD ctx md` in its precondition (`notes/errdesc-ghost-plan.md`). -/
def metadata.outMD (ctx : GoInterfaceOk) (md : Option (GoString → Option (List GoString))) :
    IProp GF :=
  iprop(∃ v : GoInterface,
    _root_.Perennial.context.ctxValue ctx metadata.mdOutgoingKeyAny (· = v) ∗
    metadata.outgoingHeld v md)

instance metadata.outMD_persistent (ctx : GoInterfaceOk)
    (md : Option (GoString → Option (List GoString))) :
    Persistent (metadata.outMD (GF := GF) ctx md) := by
  unfold metadata.outMD; infer_instance

/-- **`ctx`'s outgoing metadata is grpc's, as Perennial's chain says** (persistent): some `md`
(`outMD`). Carried by `WithCancel` and the deadline constructors (`ctxValueFrom`) and by a `valueCtx`
at another key. -/
def metadata.outgoingCtxOkC (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ md : Option (GoString → Option (List GoString)), metadata.outMD ctx md)

instance metadata.outgoingCtxOkC_persistent (ctx : GoInterfaceOk) :
    Persistent (metadata.outgoingCtxOkC (GF := GF) ctx) := by
  unfold metadata.outgoingCtxOkC; infer_instance

/-- **`ctx`'s peer is the transport's** (persistent), as Perennial's chain says: `Value(peerKey{})` returns one
value `v` on every call, which `peer.FromContext`'s callers accept (`peerHeld`). -/
def peer.peerCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ v : GoInterface, _root_.Perennial.context.ctxValue ctx peer.peerKeyAny (· = v) ∗
    peer.peerHeld v)

/-- **`ctx`'s span is otel's** (persistent), as Perennial's chain says. -/
def trace.spanValOk (ctx : GoInterfaceOk) : IProp GF :=
  _root_.Perennial.context.ctxValue ctx trace.spanKeyVal trace.spanRes

/-- **A context value, possibly nil, whose span is otel's** (persistent): what
`trace.SpanContextFromContext(ctx)` needs (`SpanFromContext` returns the no-op span for a nil
`ctx`, without calling `Value`: `examples/premisefix/k8sctx`). -/
def trace.spanValOkNil (ctx : GoInterface) : IProp GF :=
  iprop(⌜ctx = GoInterface.nil⌝ ∨ ∃ ci : GoInterfaceOk, ⌜ctx = GoInterface.ok ci⌝ ∗ trace.spanValOk ci)

instance peer.peerCtxOk_persistent (ctx : GoInterfaceOk) :
    Persistent (peer.peerCtxOk (GF := GF) ctx) := by
  unfold peer.peerCtxOk; infer_instance
instance trace.spanValOk_persistent (ctx : GoInterfaceOk) :
    Persistent (trace.spanValOk (GF := GF) ctx) := by
  unfold trace.spanValOk; infer_instance
instance trace.spanValOkNil_persistent (ctx : GoInterface) :
    Persistent (trace.spanValOkNil (GF := GF) ctx) := by
  unfold trace.spanValOkNil; infer_instance

/-- **A context's library values are well formed** (persistent): what callers carry, as Perennial's
chain says (`context.ctxValue`), so that `WithCancel`, the deadline constructors and `WithValue` at
another key carry it (Go's `value` walks their parents' fields and calls no `Value` method of theirs). -/
def context.libCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(metadata.incomingCtxOk ctx ∗ metadata.outgoingCtxOkC ctx ∗ peer.peerCtxOk ctx ∗
    trace.spanValOk ctx)

instance context.libCtxOk_persistent (ctx : GoInterfaceOk) :
    Persistent (context.libCtxOk (GF := GF) ctx) := by
  unfold context.libCtxOk; infer_instance

end defsLC

/-- The side condition of `context.libCtxOk_of_valueFromParent` at a key of the named types `tys`
(their `.ty` definitions): none of the libraries' key types. -/
syntax "context_libKeys_ne" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| context_libKeys_ne [$tys,*]) => `(tactic| (
      intro k hk k' h
      simp only [context.libKeys, List.mem_cons, List.not_mem_nil, _root_.or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
        simp only [metadata.mdIncomingKeyAny, metadata.mdOutgoingKeyAny, peer.peerKeyAny,
          trace.spanKeyVal, interface.mkOk, GoInterface.ok.injEq] at h <;> subst h <;>
        simp [google_golang_org.grpc.metadata.mdIncomingKey.ty,
          google_golang_org.grpc.metadata.mdOutgoingKey.ty, google_golang_org.grpc.peer.peerKey.ty,
          go_opentelemetry_io.otel.trace.traceContextKeyType.ty, $tys,*]))

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem context.valueAt_mono (ctx : GoInterfaceOk) (k : GoInterface) (R R' : GoInterface → Prop)
    (h : ∀ v, R v → R' v) :
    context.valueAt (GF := GF) ctx k R ⊢ context.valueAt ctx k R' := by
  iintro #H
  unfold context.valueAt
  imodintro
  iintro %Φ HΦ
  iapply H
  inext
  iintro %v %hv
  iapply HΦ
  ipureintro; exact h v hv

variable [package_sem : _root_.Perennial.context.Assumptions]

/-- `nil` at `mdIncomingKey{}` holds no metadata. -/
theorem metadata.incomingHeld_nil :
    ⊢ metadata.incomingHeld (GF := GF) GoInterface.nil none := by
  unfold metadata.incomingHeld
  ileft
  ipureintro
  exact ⟨rfl, fun vi h => by cases h⟩

/-- `nil` at `peerKey{}` is no `*Peer`. -/
theorem peer.peerHeld_nil :
    ⊢ peer.peerHeld (GF := GF) GoInterface.nil := by
  unfold peer.peerHeld
  ileft
  ipureintro
  intro vi h; cases h

/-- `nil` at `mdOutgoingKey{}` holds no outgoing metadata. -/
theorem metadata.outgoingHeld_nil :
    ⊢ metadata.outgoingHeld (GF := GF) GoInterface.nil none := by
  unfold metadata.outgoingHeld
  ileft
  ipureintro
  exact ⟨rfl, fun vi h => by cases h⟩

/-- **A context of a type `value()` does not special-case**: its own `Value` is what the chain calls,
so the WP form gives the chain's. -/
theorem context.ctxValue_raw (ctx : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop)
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    context.valueAt (GF := GF) ctx k R ⊢ _root_.Perennial.context.ctxValue ctx k R := by
  unfold context.valueAt
  iintro #H
  iapply _root_.Perennial.context.ctxValue_other ctx _ _ hty
  iexact H

/-- **A context of a type `value()` does not special-case** (k8s's `channelContext`, etcd's
`valCtx`): its own `Value` is what the chain calls, so the WP form gives `ctxInMD`. -/
theorem metadata.ctxInMD_raw (ctx : GoInterfaceOk) (v : GoInterface)
    (md : Option (GoString → Option (List GoString)))
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    context.valueAt (GF := GF) ctx metadata.mdIncomingKeyAny (· = v) ∗ metadata.incomingHeld v md ⊢
      metadata.ctxInMD ctx md := by
  iintro ⟨#Hv, #Hh⟩
  unfold metadata.ctxInMD
  iexists v
  iframe #
  iapply _root_.Perennial.context.ctxValue_other ctx _ _ hty
  unfold context.valueAt
  iexact Hv

/-- A context of a type `value()` does not special-case, answering `nil` at a key, answers what each
library accepts. -/
theorem context.libCtxOk_of_nil (ctx : GoInterfaceOk)
    (hty : ctx.ty ∉ _root_.Perennial.context.valueSpecialTypes) :
    (□ ∀ k : GoInterface, ⌜k ∈ context.libKeys⌝ -∗
      context.valueAt (GF := GF) ctx k (· = GoInterface.nil)) ⊢ context.libCtxOk ctx := by
  iintro #H
  unfold context.libCtxOk metadata.incomingCtxOk metadata.outgoingCtxOkC metadata.outMD
    peer.peerCtxOk trace.spanValOk
  isplitl []
  · iexists none
    iapply metadata.ctxInMD_raw ctx GoInterface.nil none hty
    isplitl []
    · iapply H; ipureintro; simp
    iapply metadata.incomingHeld_nil
  isplitl []
  · iexists none, GoInterface.nil
    isplitl []
    · iapply context.ctxValue_raw ctx _ _ hty
      iapply H; ipureintro; simp
    iapply metadata.outgoingHeld_nil
  isplitl []
  · iexists GoInterface.nil
    isplitl []
    · iapply context.ctxValue_raw ctx _ _ hty
      iapply H; ipureintro; simp
    iapply peer.peerHeld_nil
  · iapply _root_.Perennial.context.ctxValue_mono _ _ (· = GoInterface.nil) trace.spanRes (fun v hv => Or.inl hv)
    iapply context.ctxValue_raw ctx _ _ hty
    iapply H; ipureintro; simp

/-- A context with Perennial's `ctxValue` at a key answers as it says. -/
theorem context.valueAt_of_ctxValue (ctx : GoInterfaceOk) (k : GoInterface)
    (R : GoInterface → Prop) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ _root_.Perennial.context.ctxValue ctx k R ⊢
      context.valueAt ctx k R := by
  iintro ⟨#Hpkg, #Hv⟩
  unfold context.valueAt
  imodintro
  iintro %Φ HΦ
  iapply _root_.Perennial.context.ctxValue_Value ctx k R $$ [] [HΦ]
  · iframe #
  inext
  iintro %v %hv
  iapply HΦ; ipureintro; exact hv

theorem context.libKeys_notIntPtr (k : GoInterface) (hk : k ∈ context.libKeys) :
    _root_.Perennial.context.notIntPtrKey k := by
  intro ki h
  simp only [context.libKeys, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [GoInterface.ok.injEq] at h <;> subst h
  · unfold google_golang_org.grpc.metadata.mdIncomingKey.ty; simp
  · unfold google_golang_org.grpc.metadata.mdOutgoingKey.ty; simp
  · unfold google_golang_org.grpc.peer.peerKey.ty; simp
  · unfold go_opentelemetry_io.otel.trace.traceContextKeyType.ty; simp

/-- **A context answering `nil` at every key Perennial's model knows** (`ctxValue ... (· = nil)`
at each library key) has `libCtxOk`. -/
theorem context.libCtxOk_of_ctxValueNil (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      (□ ∀ k : GoInterface, ⌜_root_.Perennial.context.notIntPtrKey k⌝ -∗
        _root_.Perennial.context.ctxValue ctx k (· = GoInterface.nil)) ⊢
      context.libCtxOk ctx := by
  iintro ⟨#Hpkg, #H⟩
  unfold context.libCtxOk metadata.incomingCtxOk metadata.outgoingCtxOkC metadata.outMD
    peer.peerCtxOk trace.spanValOk
  isplitl []
  · iexists none
    unfold metadata.ctxInMD
    iexists GoInterface.nil
    isplitl []
    · iapply H; ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iapply metadata.incomingHeld_nil
  isplitl []
  · iexists none, GoInterface.nil
    isplitl []
    · iapply H; ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iapply metadata.outgoingHeld_nil
  isplitl []
  · iexists GoInterface.nil
    isplitl []
    · iapply H; ipureintro; exact context.libKeys_notIntPtr _ (by simp)
    iapply peer.peerHeld_nil
  · iapply _root_.Perennial.context.ctxValue_mono _ _ (· = GoInterface.nil) trace.spanRes (fun v hv => Or.inl hv)
    iapply H; ipureintro; exact context.libKeys_notIntPtr _ (by simp)

theorem context.libCtxOk_background :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      context.libCtxOk _root_.Perennial.context.backgroundCtxVal := by
  iintro #Hpkg
  iapply context.libCtxOk_of_ctxValueNil
  iframe #
  imodintro
  iintro %k -
  iapply _root_.Perennial.context.ctxValue_background

theorem context.libCtxOk_todo :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢
      context.libCtxOk _root_.Perennial.context.todoCtxVal := by
  iintro #Hpkg
  iapply context.libCtxOk_of_ctxValueNil
  iframe #
  imodintro
  iintro %k -
  iapply _root_.Perennial.context.ctxValue_todo

/-- A child of `Background()` (`WithCancel`, the deadline constructors). -/
theorem context.libCtxOk_bgFrom (ctx : GoInterfaceOk) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      _root_.Perennial.context.ctxValueFrom _root_.Perennial.context.backgroundCtxVal ctx ⊢
      context.libCtxOk ctx := by
  iintro ⟨#Hpkg, #Hf⟩
  iapply context.libCtxOk_of_ctxValueNil
  iframe #
  imodintro
  iintro %k %hk
  unfold _root_.Perennial.context.ctxValueFrom
  iapply Hf
  · ipureintro; exact hk
  iapply _root_.Perennial.context.ctxValue_background

theorem context.outgoingCtxOkC_of_libCtxOk (ctx : GoInterfaceOk) :
    context.libCtxOk (GF := GF) ctx ⊢ metadata.outgoingCtxOkC ctx := by
  iintro #H
  unfold context.libCtxOk
  icases H with ⟨-, #H, -⟩
  iexact H

/-- **What `c' = context.WithValue(parent, key, v)` answers** (persistent), as Perennial's chain says:
`v` at `key`, and what `parent` does at `nil` or a key of another type (nothing is said of another key
of `key`'s type). -/
def context.valueFromParent (parent c' key : GoInterfaceOk) (v : GoInterface) : IProp GF :=
  iprop(□ ∀ (k : GoInterface) (R : GoInterface → Prop),
    ⌜k = GoInterface.ok key ∨ ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty⌝ -∗
    ⌜k = GoInterface.ok key → R v⌝ -∗
    (⌜k ≠ GoInterface.ok key⌝ -∗ _root_.Perennial.context.ctxValue parent k R) -∗
    _root_.Perennial.context.ctxValue c' k R)

instance context.valueFromParent_persistent (parent c' key : GoInterfaceOk) (v : GoInterface) :
    Persistent (context.valueFromParent (GF := GF) parent c' key v) := by
  unfold context.valueFromParent; infer_instance

/-- At a key of another type than `key`, `c'` answers as `parent`. -/
theorem context.valueFromParent_ne (parent c' key : GoInterfaceOk) (v k : GoInterface)
    (R : GoInterface → Prop) (hk : ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty) :
    context.valueFromParent (GF := GF) parent c' key v ∗
      _root_.Perennial.context.ctxValue parent k R ⊢ _root_.Perennial.context.ctxValue c' k R := by
  iintro ⟨#Hw, #Hp⟩
  have hne : k ≠ GoInterface.ok key := fun h => hk key h rfl
  unfold context.valueFromParent
  iapply Hw $$ %k %R [] []
  · ipureintro; right; exact hk
  · ipureintro; intro h; exact absurd h hne
  · iintro -; iexact Hp

/-- At `key`, `c'` answers `v`. -/
theorem context.valueFromParent_key (parent c' key : GoInterfaceOk) (v : GoInterface)
    (R : GoInterface → Prop) (hR : R v) :
    context.valueFromParent (GF := GF) parent c' key v ⊢
      _root_.Perennial.context.ctxValue c' (GoInterface.ok key) R := by
  iintro #Hw
  unfold context.valueFromParent
  iapply Hw $$ %(GoInterface.ok key) %R [] []
  · ipureintro; left; rfl
  · ipureintro; intro _; exact hR
  · iintro %hne; exact absurd rfl hne

/-- **`WithValue` at a key of none of the libraries' types keeps `libCtxOk`.** Its side condition `hk`
at a named key type `T` (`⟨T.ty, _⟩`): `by context_libKeys_ne [T.ty]`. -/
theorem context.libCtxOk_of_valueFromParent (parent c' key : GoInterfaceOk) (v : GoInterface)
    (hk : ∀ k ∈ context.libKeys, ∀ k' : GoInterfaceOk, k = GoInterface.ok k' → k'.ty ≠ key.ty) :
    context.valueFromParent (GF := GF) parent c' key v ∗ context.libCtxOk parent ⊢
      context.libCtxOk c' := by
  iintro ⟨#Hw, #Hp⟩
  unfold context.libCtxOk metadata.incomingCtxOk metadata.ctxInMD metadata.outgoingCtxOkC
    metadata.outMD peer.peerCtxOk trace.spanValOk
  icases Hp with ⟨⟨%md, %vi, #Hi, #Hhi⟩, ⟨%omd, %vo, #Ho, #Hho⟩, ⟨%vp, #Hpe, #Hhp⟩, #Hsp⟩
  isplitl []
  · iexists md, vi; iframe Hhi
    iapply context.valueFromParent_ne parent c' key v _ _ (hk _ (by simp)); iframe #
  isplitl []
  · iexists omd, vo; iframe Hho
    iapply context.valueFromParent_ne parent c' key v _ _ (hk _ (by simp)); iframe #
  isplitl []
  · iexists vp; iframe Hhp
    iapply context.valueFromParent_ne parent c' key v _ _ (hk _ (by simp)); iframe #
  · iapply context.valueFromParent_ne parent c' key v _ _ (hk _ (by simp)); iframe #

end laws

end EtcdGrove
end Perennial
