/-
`v3compactor.newRevision` (`revision.go`). Lean-first (no Rocq counterpart); the spec-first pilot
(`notes/compactor-pilot-plan.md`, phase 1: the specs, written before the proofs).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api v3compactor

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `newRevision(lg, clock, retention, interval, rg, c)`: a revision compactor keeping `retention`
revisions, polling every `interval` (any: etcd-io/etcd#18472; `0` means five minutes),
whose `Compact` takes C1's revision permit. A zap logger (`Run` logs through it; premise fixes 6). -/
abbrev v3compactor.newRevision.spec : Prop :=
  ∀ (lg : Loc) (clk : GoInterface) (ret : w64) (itv : time.Duration) (E : CompactEnv GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor ∗ zapLoggerOk lg ∗ clockwork.clockOk clockwork.realClock clk }}
    (App (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.v3compactor.newRevision)) (Val #lg)) (Val #clk)) (Val #ret)) (Val #itv)) (Val #E.rg)) (Val #E.c))
  {{ (rc : Loc), RET #rc; isRevision rc E (sint.Z ret) }}

end spec

end EtcdGrove
end Perennial
