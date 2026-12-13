/-
Lean-first (no Rocq counterpart).

# etcd's environment assumptions with the clock's drift and the run's length (etcd-grove#90 S3, D1 (a)) [Trusted definition!]

`etcdLeaseClockAssumption timing noExpiry start` (D1 (a), approved #84 7678885053, 7678950242; packet
`/shared/tmp/lease-d1a-packet.md` §1b): the files' assumption always, the clocks' (`Clock.EnvAssumption`) when
`timing ∨ noExpiry`, and the run-length bound (`Clock.RunAssumption start leaseRunSpan`) when `noExpiry`; it
replaced form (B)'s `etcdClockEnvAssumptionWhen`. `etcdClockEnvAssumption`: `etcdEnvAssumption` (the file extension's, `FsExts.lean`) and the clock's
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

/-- etcd's `lease.MaxLeaseTTL` since lease-fix12 (946080000 s, 30 × 365 days), in nanoseconds. -/
def leaseTTLCapNs : Nat := 946080000 * 10 ^ 9

/-- **The run length the no-expiry workloads are covered for**: `MaxLeaseTTL / (1 + ρ)` of real time
(≈ 8.6007·10¹⁷ ns, about 27.27 years). In that time a machine's monotonic clock, at most 10% fast,
advances by less than `MaxLeaseTTL`. -/
def leaseRunSpan : Rat := (leaseTTLCapNs : Rat) / (1 + Clock.rho)

/-- **etcd's environment assumptions, with the clocks' when a workload reads lease time**:
- the files' (`etcdEnvAssumption`), always;
- the clocks' drift and reading clauses (`Clock.EnvAssumption`), when `timing ∨ noExpiry`;
- and the run-length bound (`Clock.RunAssumption start leaseRunSpan`), when `noExpiry`. -/
abbrev etcdLeaseClockAssumption [GooseExts] [GooseSemantics] [GoGlobalContext] [ElemExt Fs.fsExt]
    [ElemExt clockExt] (timing noExpiry : Prop) (start : Nat) : Robustness.Assumption :=
  ((etcdEnvAssumption).and ((Clock.EnvAssumption).when (timing ∨ noExpiry))).and
    ((Clock.RunAssumption start leaseRunSpan).when noExpiry)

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
