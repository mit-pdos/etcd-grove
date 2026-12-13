# Named fields in trusted text (S3's `ReadingCond`, 2026-12-08)

`Clock.ReadingCond` (`GooseLang/Ext/Clock/EnvAssumption.lean`) is trusted: the condition the clock's
environment assumption puts on each reading `(sec, nsec, mono, real)` after the boot's previous one
(etcd-grove#90, S3; `notes/lease-timing-s3-packet.md`).

## The first version

```lean
def ReadingCond (prev : Option (w64 × Nat)) (x : ClockRead) : Prop :=   -- x = (sec, nsec, mono, real)
  (∀ p, prev = some p → driftOk p (x.2.2.1, x.2.2.2)) ∧
  0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 62 ∧ time.wallMonoWindow x.1 ∧ sint.Z x.1 < wallLimitSec
```

## The critique

Upamanyu approved its meaning but found `x.2.2.1` unreadable: "it would be nicer to restate with
named fields" (#90 7510106289, 7510110967). A reader of trusted text has to count components to know
that `x.2.2.1` is the monotonic value and `x.1` the wall clock's seconds.

## The approved spec

```lean
def ReadingCond (prev : Option (w64 × Nat)) : ClockRead → Prop
  | (sec, _nsec, mono, real) =>
    (∀ p, prev = some p → driftOk p (mono, real)) ∧
    0 < sint.Z mono ∧ sint.Z mono < 2 ^ 62 ∧ time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec
```

with `Clock.readingCond_eq` (the old body, `Iff.rfl` on each reading), so that the change needed no new
approval of its meaning, and the proofs that read the projections use the lemma.

## What it shows

- Bind a tuple's components by name (a pattern, or a structure), never by projections, in trusted and
  spec text.
- A readability restatement of approved text comes with a lemma equating it to the approved form.
