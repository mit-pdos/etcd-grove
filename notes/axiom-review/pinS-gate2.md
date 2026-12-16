# Pin gate G-5 and witness substitution of `val` opaques only (#94 batch S, 2026-12-16)

Approved by coordinator-E, #94 7761352652 (ruling (i)): G-5, the val-only witness rule, the one
baseline growth line, and the 11 rejected witnesses recorded as option (a).

## The rules (etc/PinCheck.lean)
- **G-5, extension step relations.** An `ExtSemantics` instance declared in a `GooseLang.Ext` module
  (an extension's trusted semantics) is an atom of the walk, as an abstract `GooseSemantics` binder
  already is. Clears `unpinned encoding.gob.{Decoder.Decode,Encoder.EncodeW,NewDecoder,NewEncoder}.implOk
  ?[?]`: the `FuncResolve f ts` of the reflection extension's `ReflectOpStep`, reached through the
  concrete `netShaExtsSemantics`. A table claim beside the semantics, or an `ExtSemantics` declared
  elsewhere, is still found (`unpin_g5_beside`, `unpin_g5_local`).
- **Witnesses replace only function bodies.** Only `val` opaques (a trusted `X.impl`, a goose `X.init`)
  are holes of the witness match; any other opaque (a predicate) must appear unchanged. A candidate
  that only matches by replacing one is rejected as `replaces opaques that are not function bodies`.
  Selftests `clear_w3_*`, `flag_Error_w3_pred`, controls `--witness-any-opaque`.

## The 11 witnesses now rejected: option (a)
Each set an opaque predicate to `True`, which proves the statement of another predicate, not the
axiom's post. Honest witnesses need a **shared model of `vecLabels` / `histogramOk` /
`latencyTrackerOk`** (option (a), #94 7742572960); none is written here.

| axiom (`Perennial.EtcdGrove.`) | predicate the witness replaced |
|---|---|
| `metrics.NewEtcdMetricsTracker.implOk` | `metrics.latencyTrackerOk` |
| `metrics.OperationLatencyTracker.Record.implOk` | `metrics.latencyTrackerOk` |
| `prometheus.CounterVec.WithLabelValues.implOk` | `prometheus.vecLabels` |
| `prometheus.GaugeVec.With.implOk` | `prometheus.vecLabels` |
| `prometheus.GaugeVec.WithLabelValues.implOk` | `prometheus.vecLabels` |
| `prometheus.HistogramVec.WithLabelValues.implOk` | `prometheus.vecLabels`, `prometheus.metric.histogramOk` |
| `prometheus.NewCounterVec.implOk` | `prometheus.vecLabels` |
| `prometheus.NewGaugeVec.implOk` | `prometheus.vecLabels` |
| `prometheus.NewHistogram.implOk` | `prometheus.metric.histogramOk` |
| `prometheus.NewHistogramVec.implOk` | `prometheus.vecLabels` |
| `prometheus.histogram.Observe.implOk` | `prometheus.metric.histogramOk` |

(`vecLabels`: `Proof/github_com/prometheus/client_golang/prometheus/Labels.lean`; `histogramOk`:
`.../prometheus/MetricRep.lean`; `latencyTrackerOk`: `Proof/k8s_io/apiserver/pkg/storage/etcd3/metrics/Tracker.lean`.) Only `Record`'s
axiom claims an interface method in its conclusion, so it is the only one whose row returns:
`dyn-cb metrics.OperationLatencyTracker.Record.implOk .Error`, added to `etc/pin-baseline.txt` (approved
growth, 7761352652). The other ten have no interface-method row; they lose the witness of their
`opaque` body only (listed by `etc/pin-check.py -v` among the axioms over an opaque body without a
valid witness). Witnesses that keep the predicate unchanged (`etcdserver.init_0_implOk`'s, with
`vecLabels`) or replace a `val` opaque (`runtime.GOOS_linux`, `GOARCH_amd64`) are still accepted.

## After p2-pinP (lean c4f74b13815): go_craq's log witnesses
pinP's `go_craq.LoggerPrintf.implOk_witness` and `LoggerPrintln.implOk_witness` replaced the opaque
predicate `StdLogger` by `True`; the rule rejected them and their `dyn .Error` rows returned. `StdLogger`
is only a premise of those specs, so the witnesses now state them of `StdLogger` itself (same model, same
proof: `Craq/.../LogAx.lean`); both rows clear, no growth. `LogDefault.implOk_witness` still sets
`StdLogger := True` (its post produces `StdLogger l`, so a model needs a fact about it: option (a), a
shared model of `StdLogger`); it is rejected, with no row (its axiom has no interface-method claim).

## QuePaxa registry (after p2-pinS, lean 76252650e5d): option (a), accepted by E (#94 7763783123)
Six registration axioms of `QuePaxa/Proof/raxos/replica/src/PerTypeConsensus.lean` state
`grpcReqModelOf GF T.ty = some …` / `grpcRepModelOf GF T.ty = some …` over the opaque registries of
`Proof/google_golang_org/grpc/InvGrpcBase.lean` (not `val` bodies); their `_witness` theorems read the
registry as `consensusReqModel`/`consensusRepModel`, which the val-only rule rejects. Each axiom is about
the registry itself, so no witness can keep it opaque: **needs a shared model of the gRPC message
registry** (option (a)). Their rows return to the baseline (`dyn-cb` `.Error`, `.Get`, `.Put` each, 18):

| axiom (`Perennial.raxos.msg.`) | registry replaced |
|---|---|
| `pbDecideRequestT_reqReg` | `grpcReqModelOf := consensusReqModel` |
| `pbDecisionsT_reqReg` | `grpcReqModelOf := consensusReqModel` |
| `pbProposerMessageT_reqReg` | `grpcReqModelOf := consensusReqModel` |
| `pbEmptyT_repReg` | `grpcRepModelOf := consensusRepModel` |
| `pbDecideResponseT_repReg` | `grpcRepModelOf := consensusRepModel` |
| `pbRecorderResponseT_repReg` | `grpcRepModelOf := consensusRepModel` |

E's ruling (#94 7763783123): (a), baseline +18 accepted. The registry is shared with etcd's message types, so
a QuePaxa-only table is the same unchecked reading as the 11; the fix is a per-registry
shared-interpretation module (one table for every axiom naming `grpcReqModelOf`/`grpcRepModelOf`,
accepted as a unit), for a later batch.
