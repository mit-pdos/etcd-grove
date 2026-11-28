/-
`trace.WithTimestamp` (`config.go`: `timestampOption(t)`), proved over its body. Lean-first (no Rocq
counterpart); pr-nocrash/etcd-22774 (2026-11-27): `traceutil.Trace.InsertStep` calls it since
etcd-io/etcd#22774.
-/
module

public import GeneratedProof.go_opentelemetry_io.otel.trace
public import Perennial.Proof.time
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI 

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `trace.WithTimestamp(t)`: a span event option (an event's timestamp: no effect the model
sees); it returns. -/
abbrev trace.WithTimestamp.spec : Prop :=
  ∀ (t : _root_.Perennial.time.Time),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_opentelemetry_io.otel.trace }}
    (App (Val (@! go_opentelemetry_io.otel.trace.WithTimestamp)) (Val #t))
  {{ (o : GoInterface), RET #o; True }}

end spec

end EtcdGrove
end Perennial
