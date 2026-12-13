# S3's packet: the clock-drift assumption and the lease-timing statement change (etcd-grove#90)

For Upamanyu (through coordinator-E) and, through etcd-grove-03, for Frans (#90 7467644316, 7467672778).
Branch `lease-timing/2026-12-06`. Nothing here is in a top-level statement yet: (d) and (e) are drafts,
landing with S5 (#90 7460483381). The Lean of (a) is built (`GooseLang/Ext/Clock/EnvAssumption.lean`,
`Robustness/AssumptionAnd.lean`), with its sanity facts proved (`GooseLang/Ext/Clock/EnvFacts.lean`) and the
draft combination with etcd's assumption (`Proof/.../examples/lib/etcdstart/ClockEnv.lean`).

## (a) The assumption

### Lean text (trusted: `GooseLang/Ext/Clock/EnvAssumption.lean`, `Robustness/AssumptionAnd.lean`)

```lean
-- GooseLang/Ext/Clock/RealTime.lean (existing; statement vocabulary from now on)
def rho : Rat := 1 / 10
def driftOk (x y : w64 × Rat) : Prop :=
  (1 - rho) * (y.2 - x.2) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ∧
    ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ≤ (1 + rho) * (y.2 - x.2)

-- GooseLang/Ext/Clock/EnvAssumption.lean (new)
def ReadingOk (s s' : ClockLocal) (e' : Expr) : Prop :=
  (∀ τ τ', s.lastReal = some τ → s'.lastReal = some τ' → driftOk (s.last, τ) (s'.last, τ')) ∧
  (∀ (sec : w64) (nsec : w32) (mono : w64), e' = Val (PairV (PairV #sec #nsec) #mono) →
    0 < sint.Z mono ∧ time.wallMonoWindow sec)

def extReading [ElemExt clockExt] : DistCfg → DistCfg → Prop :=
  ExtStepAssumption (fun ext op _ σ e' σ' => ext = clockExt.name → op = "now" →
    ReadingOk (extLocal clockExt σ.world) (extLocal clockExt σ'.world) e')

def EnvAssumption [ElemExt clockExt] : Assumption :=
  ⟨extReading, fun _ _ => True⟩

-- Robustness/AssumptionAnd.lean (new)
def Assumption.and (A B : Assumption) : Assumption :=
  ⟨fun c c' => A.step c c' ∧ B.step c c', fun σ σ' => A.crash σ σ' ∧ B.crash σ σ'⟩
def Assumption.when (P : Prop) (A : Assumption) : Assumption :=
  ⟨fun c c' => P → A.step c c', fun σ σ' => P → A.crash σ σ'⟩
```

The names it reads are S2's (Perennial `195c7a6bd`, `GooseLang/Ext/Clock/Impl.lean`): `ClockLocal` is a machine's
clock state, `last` its boot's latest monotonic reading (`int64` nanoseconds) and `lastReal` the real time of
that reading (`none` before the boot's first reading; a crash sets it back to `none`); a reading (`"now"`)
returns `(sec, nsec, mono)` and sets `last := mono`, `lastReal := some τ'`, where `τ'` is the real time it
chooses, at least the current one (`ClockGlobal.now`, a rational that no program observes). `time.wallMonoWindow
sec` is Perennial's `-2682288000 ≤ sint.Z sec < 5907646592` (`Perennial/Proof/time/Base.lean`). `ExtStepAssumption`
and `Assumption` are `Robustness/Statement.lean`'s, the shape of the file system's `Fs.EnvAssumption`.

### English

On every machine, every clock reading that is not the first of its boot shows, since the previous reading of the
same boot, an advance of the monotonic clock between 0.9 and 1.1 times the real time that passed between the two
readings; and every reading's monotonic value is positive and its wall-clock seconds lie between 1885 and 2157.
Crashes and all other steps are unconstrained. Real time is the one S2's semantics records with each reading.

This is the **step form** (consecutive readings of one machine and boot): adding the bounds of the steps up gives
the bound between any two readings of a boot (`Clock.histOk_pair`, proved), and `driftOk_iff_step`
(`DriftLemmas.lean`) shows the step form no stronger than the trace form `DriftOk` (a labelling of the whole
trace). With S2's recorded real times as the labelling, the two are the same condition.

### Sanity (proved, `GooseLang/Ext/Clock/EnvFacts.lean`)

- `extReading_of_noReading`, `extReading_refl`, `envAssumption_crash`: a thread step that is not a reading, a step
  that changes nothing, and every crash satisfy it. It constrains the values a reading returns (and its
  model-only real time), never which program steps are taken.
- `readingOk_perfect`: a perfect clock's reading is allowed (advanced by exactly the real time elapsed, positive,
  wall clock in the window).
- `reading_exists`: from every state, S2's step of `"now"` has an allowed outcome: the boot's first reading
  always; a later one whenever its previous value is positive and stays below `2^63` when advanced by a whole number of
  nanoseconds at least the real time elapsed. So it can block a reading only once the boot's monotonic clock
  would have to pass `int64`'s maximum, 292 years after a reading near 0. (Positivity of the previous value
  holds in any covered execution: every earlier reading satisfied the assumption.)
- `RobustWithAssumption.and_left`, `and_when_true`, `etcdClockEnv_of_etcdEnv`: a statement proved under
  `etcdEnvAssumption` holds under the combination (it covers fewer executions); `of_and_when_false`: where the
  condition `P` of `Assumption.when` fails, the combination is `etcdEnvAssumption` alone (they cover the same
  executions).

## (b) ρ = 10%, and the margin

`rho = 1/10` (`GooseLang/Ext/Clock/RealTime.lean`; the workload's `rhoPpm = 100000`,
`examples/etcd/dist/leasetiming/leasetiming.go`). Upamanyu's answer (#90 7461295694): the more realistic choice.
It holds for the target stock-ext4 configuration as configured: chronyd adjusts the clock through `adjtimex`'s
`ADJ_TICK | ADJ_FREQUENCY`, whose range is ±10%, and the stock-ext4 configuration's `chrony.conf` sets no `maxslewrate`, so chronyd's
default 83333.333 ppm applies, below 10% (`examples/clockdrift/results.md`, "Not measured (configuration,
read from files)"). The measured oscillator error is far smaller (4.994 ppm, corrected to a residual of
0.000 ± 0.007 ppm: `results.md`'s table). What remains assumed (`examples/clockdrift/doc.go`): chronyd is the only
`adjtimex` writer, no kernel PLL beyond chronyd's use of it, no suspension within a boot, the oscillator
within ρ. ρ is one named constant: the lease proof's chain is margin-free, so a tighter ρ later (a slew cap on
the stock-ext4 configuration, a measured bound) changes the constant and the workload's margin, with no re-proof.

The margin it implies: `marginPpm = ⌈2ρ/(1 − ρ)⌉ = 222223` (22.2%; `TestMargin` checks it is the least
`m` with `m·(10⁶ − ρ) ≥ 2ρ·10⁶`). A cache relying on a lease of TTL `t` from its read `t0` serves until
`t0 + t·(1 − margin)`: about 7.8 s of a 10 s lease. (`margin ≥ 2ρ/(1 + ρ)` suffices for the proof; the
workload's rounds up the slightly larger `2ρ/(1 − ρ)`.)

## (c) The reading clause: wall clock in Go's window, monotonic value positive

Text: the second conjunct of `ReadingOk`, `0 < sint.Z mono ∧ time.wallMonoWindow sec`.

Why. Go's `time.Now` keeps the monotonic reading in the `Time` it returns only if the runtime's monotonic value
is not 0 and the wall clock's seconds since 1885 fit `Time.wall`'s 33-bit field (`uint64(sec)>>33 == 0`);
otherwise the `Time` has only its wall clock, and `Sub`, `Until`, `Before` compare wall clocks, which S2's
semantics leaves arbitrary (it may step, go back, be anything). Perennial's `time.Now.spec` says exactly this:
`mono ≠ 0 → wallMonoWindow sec → t.hasMono = true`. The lessor's expiry (`refresh`'s `Now().Add(ttl)`) and
`Remaining`'s `Until(expiry)` therefore follow the monotonic clock only under the clause. Without it a real
expiry bound exists only when the reading happens to have a monotonic part (`lease.realExpiry` is `none`
otherwise), and stage B's promises (`validUntil L X`, `X ≤ E`) need one at every grant and renewal.

Positivity (`0 < mono`, stronger than `mono ≠ 0`): **new, for decision**. `lease.realExpiry` also needs the
anchor reading positive (`0 < sint.Z a.mono`), with which the `int64` arithmetic of `runtimeNano()`
(`nanoOf`: a non-positive value reads as 1) and of `startNano` does not wrap. On Linux the runtime's
`nanotime` is `CLOCK_MONOTONIC`, the time since boot, positive once the system runs (assumed, cited from
the kernel's definition; not measured). If Upamanyu prefers `mono ≠ 0` (Go's own test) the stage-B proof must
cope with non-positive anchors; the clause is one conjunct to change.

Is the window clause needed at all? Yes, as above: no part of the semantics bounds the wall clock, and Go
silently drops the monotonic reading outside the window. It costs nothing on real machines (a wall clock before
1885 or after 2157).

## (d) `TopLevelDefs.lean` (the scw-proof branch's change, verbatim)

`git diff db36b72b3a origin/lease-scw-proof/2026-12-06 -- Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelDefs.lean`:

```diff
@@ -74,11 +74,14 @@ structure ServerCfg where
 
 /-- Go's `deployment.Workload`: its kind (`deployment.Kind`, an `int`: `KV` 0, `Watch` 1, `Cache` 2,
 `Compact` 3, `PutGet` 4, `Auth` 5, `AuthLease` 6, `LeaseRead` 7, `LeaseCatchup` 8, `LeaseExpiry` 9,
-`Durable` 10) and its two parameters. -/
+`Durable` 10, `LeaseTiming` 11) and its parameters (`MaxTTL`, `Writers`: `LeaseTiming`'s largest TTL and
+its writer machines; the other kinds ignore them). -/
 structure Workload where
   kind : w64
   clients : w64
   ops : w64
+  maxTTL : w64
+  writers : w64
 
 /-- Go's `deployment.Deployment`: the members (in the initial cluster's order), the token, the server
 configuration, the workloads (each run by an orchestrator machine) and, per workload, its client
@@ -164,7 +167,8 @@ variable [GooseExts] [GoGlobalContext]
 open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
 /-- **The deployment as a Go value**: the composite literal
 `deployment.Deployment{Members: []deployment.Member{{Name: …, Peer: …, Client: …}, …}, Token: …,
-Cfg: deployment.ServerCfg{…}, Workloads: []deployment.Workload{{Kind: …, Clients: …, Ops: …}, …},
+Cfg: deployment.ServerCfg{…}, Workloads: []deployment.Workload{{Kind: …, Clients: …, Ops: …, MaxTTL: …,
+Writers: …}, …},
 Nodes: [][]string{{…}, …}}`, field for field `d`. -/
 def deploymentLit (d : Deployment) : Expr :=
   let str (s : GoString) := ElementExpression go.string (Val #s)
@@ -175,7 +179,8 @@ def deploymentLit (d : Deployment) : Expr :=
       fld go!"Client" go.string (Val #m.client)]))
   let workloadE (w : Workload) := KeyedElement none (ElementExpression deployment.Workload.ty
     (lit deployment.Workload.ty [fld go!"Kind" deployment.Kind.ty (Val #w.kind),
-      fld go!"Clients" go.int (Val #w.clients), fld go!"Ops" go.int (Val #w.ops)]))
+      fld go!"Clients" go.int (Val #w.clients), fld go!"Ops" go.int (Val #w.ops),
+      fld go!"MaxTTL" go.int64 (Val #w.maxTTL), fld go!"Writers" go.int (Val #w.writers)]))
   let nodesE (ns : List GoString) := KeyedElement none (ElementExpression (go.GoType.SliceType go.string)
     (lit (go.GoType.SliceType go.string) (ns.map (fun n => KeyedElement none (str n)))))
   lit deployment.Deployment.ty
```

**Class T** is not statement text: it is the proof's case split of a well-formed deployment
(`Proof/.../etcd/dist/DeploymentClass.lean` on `lease-scw-proof/2026-12-06`, `class_authOff`'s fifth disjunct; the
statement takes no premise on the deployment, which every program checks in Go). For the record, with auth off:

```lean
-- T: one `leaseTiming` (11) and otherwise at most `leaseRead` (it grants leases and writes keys, `Compatible`)
(∃ (j : Nat) (s : Workload) (ns : List GoString), d.workloads[j]? = some s ∧ d.nodes[j]? = some ns ∧
  s.kind = W64 11 ∧
  (∀ (j' : Nat) (w' : Workload), d.workloads[j']? = some w' → j' ≠ j → w'.kind = W64 7) ∧
  (∀ (j' : Nat) (ns' : List GoString), d.nodes[j']? = some ns' → j' ≠ j → ns' = []) ∧
  ns.length < 2 ^ 31 ∧ (ns.length : Int) = sint.Z s.clients + sint.Z s.writers ∧
  lmOf d = .revocable)
```

with `lmOf d = .revocable` for a deployment with a `leaseTiming` workload (its leases expire), and the typed
mirror's constructor `| leaseTiming (caches writers ops : Nat) (maxTTL : Int)` (`DeploymentDefs.lean`; its Go
encoding `w.kind = W64 11 ∧ sint.Z w.clients = c ∧ sint.Z w.writers = n ∧ sint.Z w.ops = o ∧ sint.Z w.maxTTL = t`;
bounds `c < 2^30 ∧ n < 2^30 ∧ (c + n)·o < 2^60`, as Go's `boundsOk`). Class T's start gives its machines
`True` for now (`wlShare_leaseTiming`); those shares become real resources before a proof uses them, and never
reach an exported statement while `True` (#90 7467644316).

## (e) The top-level statements (draft)

`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/TopLevelRobustness.lean`: `etcd_robust.spec` (`etcd_safe`)
and `etcd_robust_nocrash.spec` gain the clock assumption. No other statement does: `mvccfull`, `kvremote`,
`putget`, `putgetk`, `etcd/all`, `k8s/*` run no `LeaseTiming` workload, and keep `etcdEnvAssumption`.

Two forms; **(B) is proposed**, because it leaves every existing deployment's meaning unchanged (f).

**Before** (both statements, last line):

```lean
    RobustWithAssumption etcdEnvAssumption (servers d σs) (clients d σc ++ nodeMachines d σn) g
      (threads := etcdThreads) (bound := etcdSteps)
...
    RobustWithAssumption etcdEnvAssumption [] (machines d σs σc σn) g (threads := etcdThreads)
      (bound := etcdSteps)
```

**After, (B)** (the clock assumption only for a deployment with a `LeaseTiming` workload):

```lean
    RobustWithAssumption
      (etcdClockEnvAssumptionWhen (∃ w ∈ d.workloads, w.kind = W64 11))
      (servers d σs) (clients d σc ++ nodeMachines d σn) g
      (threads := etcdThreads) (bound := etcdSteps)
...
    RobustWithAssumption
      (etcdClockEnvAssumptionWhen (∃ w ∈ d.workloads, w.kind = W64 11))
      [] (machines d σs σc σn) g (threads := etcdThreads) (bound := etcdSteps)
```

**After, (A)** (for every deployment): `etcdClockEnvAssumption` in place of `etcdEnvAssumption`.

Both from `Proof/.../examples/lib/etcdstart/ClockEnv.lean`:

```lean
abbrev etcdClockEnvAssumption … : Robustness.Assumption :=
  (etcdEnvAssumption).and Clock.EnvAssumption
abbrev etcdClockEnvAssumptionWhen … (P : Prop) : Robustness.Assumption :=
  (etcdEnvAssumption).and ((Clock.EnvAssumption).when P)
```

The header's paragraph "**The environment assumptions**" gains, after the crash sentence:

> **The clocks** (`Clock.EnvAssumption`, `GooseLang/Ext/Clock/EnvAssumption.lean`; for a deployment with a
> `LeaseTiming` workload, #90): every clock reading that is not its boot's first advanced the machine's
> monotonic clock by between 0.9 and 1.1 times the real time since the boot's previous reading (ρ = 10%,
> chronyd's range on the stock-ext4 configuration; real time is S2's, recorded with each reading and never observed by a
> program), every reading's monotonic value is positive, and every reading's wall clock is between 1885 and
> 2157 (so that `time.Now` keeps its monotonic reading). An execution in which a reading breaks this is covered
> up to that reading.

and the list of workloads in "**For every deployment**" gains "lease timing (a lease-based cache checked for
linearizability)". The docstring of `etcd_robust.spec` says "in every execution etcd's environment assumptions,
and for a lease-timing deployment the clocks' drift, cover".

## (f) Which existing deployments' meaning changes

- **`MaxTTL`/`Writers`: none.** Go reads them only for `LeaseTiming`: `NodeCount`'s and `boundsOk`'s
  `LeaseTiming` cases (`examples/etcd/dist/deployment/deployment.go`), `client.go`'s `RunLeaseTiming(…, w.MaxTTL)`
  and `nodes.go`'s `leasetiming.Node(…, w.MaxTTL)`. No other kind's code, `WellFormed` or `Compatible` reads them,
  and no Go code compares `Workload` values whole. The typed mirror's `Encodes` of every other kind constrains
  `kind`, `clients`, `ops` only. So a deployment of another kind runs the same for every value of the two fields;
  the statement now quantifies over them too, which adds copies of each such deployment, all with the same
  executions. (On `lean` the Lean `Workload` has no such fields, so `deploymentLit` passes them as 0; on this
  branch the translated Go already dispatches kind 11, so today's text there covers `LeaseTiming` deployments
  with `MaxTTL = Writers = 0` only: the change widens it to all of them, as the wiring intends.)
- **The clock assumption: none under (B); under (A), every deployment's covered executions narrow.** The members
  read the clock for every kind (etcd's lessor, `idutil`, gRPC, zap's timestamps), and so do existing clients
  (`lintest`'s history clock, `time.Since`; `remote`'s deadline, `time.Now`). Under (A), an execution of any
  existing deployment in which some machine's clock drifts by more than 10%, reads a non-positive monotonic
  value, or has its wall clock outside 1885-2157 stops being covered at that reading. Under (B) the clause applies
  only when a workload has kind 11 (`Assumption.when`), so every existing deployment (no kind 11) is covered
  exactly as today (`RobustWithAssumption.of_and_when_false` with `and_left`: the same covered executions).
- `Hexp` (`needsNoExpiry`) is unchanged: `leaseTiming` does not need it (`needsNoExpiry` is `authLease` and
  `leaseCatchup` only).

## (g) What stays interim

- **`Clock.interim_readingDrift_law`** (`Proof/time/ClockDriftInterim.lean`): the pairwise bound between two
  `machineReadingAt` readings of one boot. The transfer (S3's part 3) cannot discharge it yet; see
  `notes/perennial-changes.md`, "The clock: a reading's drift bound from an execution assumption". Its
  pure core is proved (`Clock.histOk_pair`, `histOk_clockPairOk`). The law is also not provable **in its
  present form** by any transfer: it is an entailment between two persistent ghost fragments, true of S2's
  state interpretation's lists but not of every `HeapGS` a proof could build, so its replacement is a fact
  obtained at a reading, inside the interpretation (`readAU`'s update gaining the bound against every earlier
  reading of the boot), which changes `readAU`, `Remaining.wp_proof` and `time.now.atomic_wp_proof` slightly,
  not only the Link.
- The lease client's interim specs, `RunLeaseTiming`/`leasetiming.Node` (`sorry`) and class T's `True` shares, on
  the scw-proof branch (#90 7467644316): unchanged by S3.
- The statement change itself ((d), (e)): a draft, landing with S5.

## Delta 2026-12-07 (S2's revision)

For Frans and Upamanyu (through etcd-grove-03; #90 7473730123, 7475447842). S2's clock now keeps real time as
`ClockGlobal.now : Nat` (nanoseconds) and, per machine, only `ClockLocal.last : Option (w64 × Nat)`, the boot's last
reading with its real time (`none` after a crash); `lastReal`, the reading log `clockLog` and the `Rat` real time are
gone (Perennial `lease-clock/2026-12-06` @ 5519c6f70). `EnvAssumption.lean`'s text changes accordingly, and gains the
two bounds the lease cache's deadline needs. `extReading`, `EnvAssumption`, `rho`, `Assumption.and`/`.when` and the
combinations of (e) are unchanged. Branch `lease-s3rev/2026-12-07`.

### `driftOk` (`GooseLang/Ext/Clock/RealTime.lean`)

Before:
```lean
def driftOk (x y : w64 × Rat) : Prop :=
  (1 - rho) * (y.2 - x.2) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ∧
    ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ≤ (1 + rho) * (y.2 - x.2)
```
After:
```lean
def driftOk (x y : w64 × Nat) : Prop :=
  (1 - rho) * ((y.2 : Rat) - (x.2 : Rat)) ≤ ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ∧
    ((sint.Z y.1 - sint.Z x.1 : Int) : Rat) ≤ (1 + rho) * ((y.2 : Rat) - (x.2 : Rat))
```
The same bound; real times are whole nanoseconds, the arithmetic still in ℚ (through casts, so no `Nat` truncation).

### `ReadingOk`, and the new `wallLimitSec` (`GooseLang/Ext/Clock/EnvAssumption.lean`)

Before:
```lean
def ReadingOk (s s' : ClockLocal) (e' : Expr) : Prop :=
  (∀ τ τ', s.lastReal = some τ → s'.lastReal = some τ' → driftOk (s.last, τ) (s'.last, τ')) ∧
  (∀ (sec : w64) (nsec : w32) (mono : w64), e' = Val (PairV (PairV #sec #nsec) #mono) →
    0 < sint.Z mono ∧ time.wallMonoWindow sec)
```
After (revised the same day for S2's `clock-hist`, Perennial `clock-hist/2026-12-07` @ 8386854bd, whose
restrictions `R` see the whole reading `(sec, nsec, mono, real)`: one condition on the reading, `ReadingCond`, in the
form of S2's restrictions, carrying the drift and the wall clock alike):
```lean
def wallLimitSec : Int := 4891363200   -- 2125-01-01T00:00:00Z, seconds since the Unix epoch

def ReadingCond (prev : Option (w64 × Nat)) : ClockRead → Prop
  | (sec, _nsec, mono, real) =>
    (∀ p, prev = some p → driftOk p (mono, real)) ∧
    0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 ∧ time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec

def ReadingOk (s s' : ClockLocal) (e' : Expr) : Prop :=
  ∀ (sec : w64) (nsec : w32) (mono : w64) (real : Nat), e' = Val (PairV (PairV #sec #nsec) #mono) →
    s'.last = some (mono, real) → ReadingCond s.last (sec, nsec, mono, real)
```
(Restated 2026-12-08 with named fields, no change of meaning, #90 7510106289: approved as
`def ReadingCond (prev : Option (w64 × Nat)) (x : ClockRead) : Prop := (∀ p, prev = some p → driftOk p (x.2.2.1,
x.2.2.2)) ∧ 0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 62 ∧ time.wallMonoWindow x.1 ∧ sint.Z x.1 < wallLimitSec`;
`Clock.readingCond_eq` proves the two equivalent, by `Iff.rfl` on each reading. Upamanyu's condition with the
approval: `clockSemStall`, `ClockStallStep` and `ClockStepSat` stay internal to the proof, named by no top-level
statement, no `Spec/` file and no axiom; `etc/tcb-collections/lease-timing.txt`'s `nomention clockSemStall`/`ClockStallStep` lines check the axioms. `ClockStepSat`,
Perennial's generic step condition, stays allowed (coordinator-E, #90 7510625687, option (a)): 21 axioms mention it,
through `lease.leaseAnchor`'s `∃ S, ClockSemOk S` and Perennial's `bootReading`; ledger 2026-12-07, "Clock-generic soundness".)
`4891363200` = 56613 days × 86400 s (155 years of 365 days, and 38 leap days: 1972 to 2124, 2100 not one).
`ReadingOk s s' e'` is S2's `ClockReadingOk ReadingCond s e' s'` (`readingOk_iff`, by `Iff.rfl`), so a run under
`Clock.EnvAssumption` takes only readings of `clockSemStall ReadingCond`, over which `ClockStepSat ReadingCond` holds
(`clockSemStall_sat`). On a step of the clock (S2's `ClockStep`: the result is a reading and `s'.last` records it)
it says what the first revision said: the drift clause, then the reading clause; the two forms differ only on
steps that are not readings, which neither constrains.

### English (replaces the paragraphs of (a) and (e))

On every machine, every clock reading that is not the first of its boot shows, since the previous reading of the
same boot, an advance of the monotonic clock between 0.9 and 1.1 times the real time that passed between the two
readings; real time is counted in whole nanoseconds (the real time between two readings is a whole number of
nanoseconds). Every reading's monotonic value is positive and below 2^62 ns: it is `CLOCK_MONOTONIC`, the boot's
uptime, so the machine has run for less than about 146 years. Every reading's wall clock is between 1885 and 2157
(Go's window) and before 2125-01-01T00:00:00Z. Crashes and all other steps are unconstrained.

### What changed, and why

- **One condition on the whole reading (`ReadingCond`; the revision for S2's `clock-hist`).** The drift clause and
  the reading clause become one condition on `(prev, (sec, nsec, mono, real))`, the form of S2's restrictions, so the
  transfer restricts the clock by `ReadingCond` alone and a proof over `clockSemStall ReadingCond` gets both clauses
  at every reading, and along the boot's history (`clockChain`). The meaning is unchanged on readings.
- **Drift: the same condition at nanosecond real time.** It reads S2's `last` (the previous reading with its real
  time) instead of `last`/`lastReal`. The one new implicit condition: real-time gaps are whole nanoseconds.
- **`mono < 2^62` (new).** The cache's deadline is `t0.Add(ttl · 777777000 ns)` with `ttl ≤ 10⁹` s, at most about
  7.8·10¹⁷ ns past the reading; with the reading below 2^62 (4.6·10¹⁸) the sum stays in `int64`, which `Time.Add`
  needs to keep the monotonic reading (`time.Time.addMonoOk`).
- **Wall clock before 2125 (new).** `Time.Add` keeps the monotonic reading only while the packed wall seconds since
  1885 stay in `[1, 2^33 − 3]` (`addSec`, up to about 2157). The deadline lies up to about 24.7 years past the
  reading, so a reading before 2125 keeps the deadline's monotonic reading (2125 + 24.7 < 2157), and the cache's
  `Before` compares monotonic values, never the wall clock (which the semantics leaves arbitrary). The lower end
  needs nothing new: `time.Now` attaches a reading only in Go's window, which `wallMonoWindow` already asks.
- **The trace form goes.** `Drift.lean` (`DriftOk`, `DriftStepOk` over a reading log) and `DriftLemmas.lean`
  (`driftOk_iff_step`) are deleted: S2 has no log, and with the real time recorded at each reading there is no
  labelling to choose, so the step form is the assumption. Pairwise bounds come from adding up the steps
  (`Clock.histOk_pair`, proved, kept in `EnvFacts.lean` as the pure core of a transfer).
- **Sanity facts (`EnvFacts.lean`, proved, adjusted):** non-reading steps, unchanged steps and crashes satisfy it;
  a perfect clock's reading is allowed (`readingOk_perfect`); from every state an allowed reading exists
  (`reading_exists`), now qualified: as long as the boot's monotonic clock stays below 2^62 ns and the wall clock
  before 2125 (a boot's first reading always; a later one whenever the previous value is positive and stays below
  2^62 when advanced by the elapsed real time).
  With `ReadingCond`: `readingOk_iff` (`ReadingOk` is `ClockReadingOk ReadingCond`), and `readingOk_perfect`,
  `reading_exists` restated over the one condition (the same hypotheses). The pure core of the transfer gains
  `histOk_of_chain` (S3's condition along a boot's readings gives the step form) and `pairOk_of_hists`; the drift bound
  between two readings of a boot is `Clock.readingDrift` (`ReadingDrift.lean`, proved from S2's `machineHist` and
  `clockChain`), which replaces the interim law `Clock.interim_readingDrift_law` (`sorry`, deleted).

### Not changed by this delta

No top-level statement's text changes: (e)'s `etcdClockEnvAssumptionWhen` names `Clock.EnvAssumption`, whose
definitions are above. (The point for the transfer raised here, that S2's first `clockSemStall R` gave its `R`
only `(prev, (mono, real))` so the wall-clock clause could not be carried by an `R`, is settled by S2's `clock-hist`:
`R` sees the whole reading, and `ReadingCond` is one `R` carrying both clauses.)
