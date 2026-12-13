---
name: scw
description: Write a self-checking workload (scw) and its top-level theorem in this repository — the test-like Go program that exercises a system's or library's client API and panics when a property fails, its deployment and `WellFormed` check, and the `Robust` statement over it, ready to be proved. Use when asked to write or review a self-checking workload (formerly a "driver") for a system or library (etcd, raft, gRPC, net/rpc, net/http, ...), to state a new top-level result, or to review or restate an existing `TopLevelRobustness` statement.
---

# Self-checking workloads and their robustness theorems

A **self-checking workload** (scw; formerly "driver") is the test-like Go program a top-level theorem verifies a system with: it exercises the system's client API and panics when a property fails. Generic support for writing them goes in the shared Go package `examples/lib/scw` (one flat package, etcd-grove#76).

**Goal:** a top-level result that says something worth trusting about the real code, with as little
in its statement as possible. Every example's top-level result is an instance of `Robust`
(`Robustness/Statement.lean`; read `notes/robustness.md` and CLAUDE.md's `Robustness/` bullet):
in every execution of the deployment's programs (machines that may crash and restart, machines that
never crash, every fault the extensions allow), no thread is stuck and none has an unrecovered
panic. A property is therefore stated **in Go**, by a program that panics when it fails, never as a
Lean predicate over traces. The driver *is* the specification.

## The driver

The driver is the Go program (usually a client, sometimes also the server side) whose panics state
what we rely on. Write it as a spec, not as a test:

- **Exercise the client API, broadly.** Call every operation of the API that its real users rely
  on (survey how etcd, k8s and the dsverify kits use it, and say so in the plan), with arguments,
  orders and concurrency chosen nondeterministically.
- **As nondeterministic as possible.** Random choices (`rand`), concurrent goroutines, arbitrary
  interleavings, arbitrary inputs within what the API accepts. Every choice the driver leaves open
  widens the set of executions the theorem covers. The theorem is proved for **all** of them, so
  breadth costs nothing in the proof and is the whole point.
- **Do not steer toward interesting executions.** No weighting, retry loops, sleeps or
  orchestration whose only purpose is to make a rare case likely in testing. The proof covers every
  execution the program can have *in principle*; a driver complicated to reach corner cases in
  practice is harder to read and proves nothing more. Prefer the simplest program whose set of
  possible executions contains the corner cases. Choices are **uniform** over the whole space the
  API accepts (operation kinds and each parameter), not a weighted mix.
- **Cover a wide range of executions; performance is not a goal.** An scw exists to cover LOTS of
  tricky executions, not to run fast. Make its ranges generous: large key spaces, transactions from
  0 operations up to the server's own limit (etcd's `MaxTxnOps`, 128 by default: going far past it
  only makes nearly every transaction a refusal), nesting, many clients and operations. Don't shrink a range, cap a
  size or simplify a checker's model so that the workload or its checker (porcupine) runs faster or
  fits in memory: executions that take long to reach are still covered by the theorem, and covering
  them is a feature. A slow or memory-hungry run is a limit of the Go *tests*, not of the program:
  run the non-vacuity tests at deployment sizes that finish (they only need to show the system is
  really exercised), and keep the program's own ranges wide. (Upamanyu, 2026-12-05: the kv scw's
  weights, 3-key space and 3-operation transactions were too narrow; the cache scw's porcupine
  blowup under heavy faults is not a reason to change its model.)
- **Easy to read.** One clearly named section per behavior relied on, each with a one-line comment
  stating the property, exercising it, and panicking (`panic(...)`) if it fails. A reader should be
  able to review the driver as the spec of the system or library.
- **Assert only what is guaranteed.** Faults (crashes, cut connections, delays, refused dials, lost
  or duplicated datagrams) come from the environment, so assert properties that hold under every
  fault the client cannot rule out: check the results of operations that reported success; handle
  errors without panicking (unless the API guarantees no error). Checkers for linearizability etc.
  (porcupine) run inside the driver and panic on `false`.
- **Report by panicking, never by exiting.** `os.Exit`, `log.Fatal` and loggers' `Fatal` are safe
  runs under `Robust` (Perennial models exit as `AngelicExit`); `etc/exit-check.py` refuses them in
  a driver.
- **Faults come from the environment, never from the program.** Don't inject duplicates, drops or
  reorderings in the driver or the system's own transport; choose an environment (a net or UDP
  extension, crashing machines) whose semantics allows them.

## The deployment and the statement

- **Layout** (CLAUDE.md, "Top-level results and trust"): `Spec/<example>/TopLevelRobustness.lean`
  states it (`def <name>.spec : Prop`) and holds the trusted definitions it names (the deployment
  type, the programs, `machines`), or a few `Spec/` files beside it do if they are a lot: the files
  to audit (vr's); `Proof/<example>/TopLevelRobustness.lean` proves it. Strongest theorem, plainest
  name.
- **No pure premises the program can establish.** Configurations (member lists, addresses, options,
  sizes) are generated or read by the Go program and validated in Go (`if !ok { return }` is a safe
  run); the theorem then covers whatever the code produces. A validation that might never pass gets
  a **Go non-vacuity test** showing it passes and the real path (each assertion) is reached, over
  many seeds.
- **No Hoare triples or other Iris function specs, not even hidden.** A function's contract at the
  trust boundary is an axiom in that function's file (`Proof/<pkg>/<fn>.lean`), like every other
  trust-boundary spec. Hidden forms count too: a premise bundle whose definition unfolds to a triple
  or WP (`putget_safe`'s `Hprem : ⊢ etcdstart.premises …`, holding `bootstrapContract`, a triple for
  `etcdserver.bootstrap`, with `bootMarshal`, `rnLoggerZapOk`, `rnTimeoutDetectorOk`); an Iris
  entailment about a package's values (`Hctx : ContextReadErrs`); a type class carrying a function's
  body or contract (`[DialWithBalancerBody]`).
- **What may remain a binder:** the package-assumption classes of the translations
  (`<pkg>.Assumptions`, field layouts), listed as trusted. An unproved start-state or environment
  fact (files as on disk, unused addresses, `ETCD_VERIFY` off) is a named axiom, visible in
  `#print axioms`, never a premise (CLAUDE.md, "Top-level results and trust").
- **The thread and step bounds.** `Robust crashing stable g threads bound` takes them separately.
  `bound` (steps) is as high as the proof allows (`2^63 - 1` through `goose_dist_adequacy_below`,
  or the proof's own cap, e.g. raft's `readyFits` at `2^61`), and the header says what caps it.
  Never lower `bound` to get a thread cap. `threads` is a cap only when the proof needs one, a named
  constant from the real limit (net/http's `2^30` reader slots); otherwise `threads := bound + 1`
  (no execution under `bound` steps reaches it, so it excludes nothing), still named. No bare
  literals anywhere in the statement: name constants or use abstract facts (`maxAddr`).
- **Fix the extensions** (an instance list such as `kvraftExts`), and state their environment
  assumptions (closed world, one process per file system, ...) in the header's prose.
- **Reuse audited definitions.** Prefer premises and vocabulary already reviewed over new ones.
- **Check the statement is not vacuous** with a Go test that runs the real programs on concrete
  deployments and shows the driver really exercises the system's code (not trivially stuck at
  startup on a liveness problem the theorem does not prove). No Lean witness of the premises'
  satisfiability is needed.
- **The header is the plan, concisely.** What it says, the premises and why each remains, the
  extensions and their environment assumptions, what is trusted. Technical, present tense: no
  history ("adapted here", "added on ..."), no narrative; those go in `notes/`. The same for every
  trusted file's documentation.
- **Example:** `examples/kvraft.md` (a decent statement, with what to improve).

## Checklist before the statement packet

1. **Unfold every premise and every class** in the statement down to its kind, and classify it:
   - *start state* (files on disk, empty roots) or *environment* (address unused, nothing else
     touches the tree) — not a premise: a named axiom, or prose for an extension's assumption
     (a fresh process and the extensions' initial states are `Robust`'s own antecedents);
   - *package assumption* of a translation (`<pkg>.Assumptions`, `FieldAssumptions`, a name's model) —
     allowed, listed as trusted;
   - *a pure fact the program could check* (configuration validity, lengths, address syntax) — not
     allowed: move it into Go (validate, `return`), with a Go non-vacuity test;
   - *a function contract* (a triple, a WP, a class carrying a body or contract) — not allowed: an
     axiom in `Proof/<pkg>/<fn>.lean`;
   - *an Iris assumption* (any `⊢ …`, any entailment over ghost or package state) — not allowed.
2. **Bounds:** `bound` the highest the proof allows, never lowered to cap threads; `threads` a cap
   only if the proof needs one (from the real limit), else `bound + 1`; both named, each with why.
3. **No bare literals:** every size, count and bound a named constant or abstract fact.
4. **Non-vacuity:** the Go test (the real programs on concrete deployments: validation passes, every
   assertion reached, many seeds); plus a concrete example instance.
5. **Extensions** fixed and listed; their environment assumptions in prose.
6. **Trust** listed in the header: translations, models, package assumptions, extensions, axioms.
7. **Header** concise and technical, no history.

## Process

1. Survey the API's real uses; write the driver's section list (behavior → call sites relying on it).
2. Write the driver and its deployment (`cmd/*`, the robust harness `examples/lib/robust`); run it
   for real (network namespaces, `netem` where the extension allows faults) and write the
   non-vacuity tests.
3. State the theorem (layout above); build the statement and an empty proof skeleton.
4. Run the checklist, then send the statement packet for review (Upamanyu reviews top-level
   statements asynchronously: keep going): the statement, the driver's section list, every premise
   with its kind and why it remains, what is trusted (extensions, models, axioms it rests on).
5. Prove it: specs, then invariants (each one fact true in every phase: the spec skill's
   `PRINCIPLES.md`, "Invariant first"), then independent proofs (CLAUDE.md, "Proof writing"); track the
   remaining axioms with an `etc/tcb-collections/<example>.txt` collection, driven to empty.
