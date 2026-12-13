/-
Lean-first (no Rocq counterpart).

# etcd's environment assumptions with the clock's drift (etcd-grove#90 S3; DRAFT, not yet in a statement)

`etcdClockEnvAssumption`: `etcdEnvAssumption` (the file extension's, `FsExts.lean`) and the clock's
(`Clock.EnvAssumption`, `GooseLang/Ext/Clock/EnvAssumption.lean`: every reading within ρ = 10% drift of the
boot's previous one in S2's recorded real time, with a positive monotonic value and the wall clock in Go's
window), together (`Robustness.Assumption.and`). The draft of `etcd_robust`'s and `etcd_robust_nocrash`'s
change (`notes/lease-timing-s3-packet.md`, (e)) states them under it instead of `etcdEnvAssumption`; it lands
with S5 (#90 7467644316). `etcdClockEnv_of_etcdEnv`: a statement under `etcdEnvAssumption` gives it under
`etcdClockEnvAssumption` (it covers fewer executions), so nothing proved under the former is lost.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import GooseLang.Ext.Clock.EnvFacts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- **etcd's environment assumptions with the clock's**: `etcdEnvAssumption`'s (the files) and
`Clock.EnvAssumption` (every clock reading within ρ = 10% drift of its boot's previous one, positive,
the wall clock in Go's window), on every step and crash. -/
abbrev etcdClockEnvAssumption [GooseExts] [GooseSemantics] [GoGlobalContext] [ElemExt Fs.fsExt]
    [ElemExt clockExt] : Robustness.Assumption :=
  (etcdEnvAssumption).and Clock.EnvAssumption

/-- **etcd's environment assumptions, with the clock's when `P`** (the draft's form (B): `P` says the
deployment has a `LeaseTiming` workload, so that no other deployment's covered executions change). -/
abbrev etcdClockEnvAssumptionWhen [GooseExts] [GooseSemantics] [GoGlobalContext] [ElemExt Fs.fsExt]
    [ElemExt clockExt] (P : Prop) : Robustness.Assumption :=
  (etcdEnvAssumption).and ((Clock.EnvAssumption).when P)

/-- A statement under `etcdEnvAssumption` holds under `etcdClockEnvAssumption`. -/
theorem etcdClockEnv_of_etcdEnv [GooseExts] [GooseSemantics] [GoGlobalContext] [lctx : GoLocalContext]
    [ElemExt Fs.fsExt] [ElemExt clockExt] {crashing stable : List (Expr × state)} {g : GlobalState}
    {threads bound : Nat}
    (h : Robustness.RobustWithAssumption etcdEnvAssumption crashing stable g threads bound) :
    Robustness.RobustWithAssumption etcdClockEnvAssumption crashing stable g threads bound :=
  Robustness.RobustWithAssumption.and_left h

end EtcdGrove
end Perennial

end
