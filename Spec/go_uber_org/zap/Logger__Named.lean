/-
zap's `(*Logger).Named(s)` (zap v1.28.0 `logger.go:154-165`: `s == ""` returns the logger, otherwise a clone
(`clone`, a copy of the `Logger` struct) with the name `s`, or `name + "." + s` by `strings.Join`). Claim #34,
stage 4 (2026-11-25; `raftConfig`'s `cfg.Logger.Named("raft")`). Lean-first.

Proved over zap's code (i85-zapnamed, 2026-12-10, ledger 2026-12-10, coordinator-E #85 7597331824; until then a
hypothesis of the server's `Link.lean`). `strings.Join`'s spec bounds its output's length (Go's `Join` panics
when it overflows an `int`), so `s` is shorter than `2^20` bytes and the result a `zapLoggerN` (its name
shorter than `2^41`), not a `zapLoggerOk` (`2^40`): no fixed name bound is preserved by `Named`.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev zap.Logger.Named.spec : Prop :=
  ∀ (l : Loc) (s : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗ ⌜s.length < 2 ^ 20⌝ }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Named")) (Val #s))
  {{ (l' : Loc), RET #l'; zapLoggerN l' }}

/-- `Named(s)` of a logger with no name: a logger named `s`, itself a `zapLoggerOk` (#102 item 3, 2026-12-28). -/
abbrev zap.Logger.Named.specE : Prop :=
  ∀ (l : Loc) (s : GoString), s.length < 2 ^ 40 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l ∗
      l.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Named")) (Val #s))
  {{ (l' : Loc), RET #l'; zapLoggerOk l' ∗ l'.[go_uber_org.zap.Logger, go!"name"] ↦□ s }}

end spec

end EtcdGrove
end Perennial
