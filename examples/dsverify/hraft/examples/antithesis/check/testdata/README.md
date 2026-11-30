# Differential-test fixtures

TLC's verdicts (through `antithesis-fm/tracekit/check/streamcheck.py`) on report streams of
hashicorp/raft, for `diff_test.go`, which compares `check.Check`'s verdict with each and needs no
Java. The scripts run where TLC is (`HRF=` a checkout of antithesishq/hashicorp-raft-formalized
with `scripts/setup.sh` done; `JOBS=` TLC runs at once, `tlcrun.py`):

- `verdicts.txt`, `extras.txt`, by `gen-fixtures.py`: `traces/` (Antithesis's 7 recorded streams,
  `antithesis-fm/traces/`) and `mutations/` (the 31 cases of their `scripts/mutate.py expect`,
  applied as `scripts/validator-tests.sh` does, cut after the event TLC stops at);
- `verdicts-fuzz.txt`, `extras-fuzz.txt`, by `gen-fuzz.py 500 1`: `fuzz/<n>.json`, random
  perturbations of the recorded streams, each stored as a patch of its trace in `traces/`;
- `verdicts-targeted.txt`, `extras-targeted.txt`, by `gen-targeted.py`: `targeted/`, hand-built
  streams for the violations and for guards nothing else reaches;
- `tlc-dir.py DIR`: the same for any directory of streams (e.g. our harness's), for
  `EXTRA_VERDICTS=DIR/verdicts.txt go test -run TestDifferentialExtra`.

Line format of `verdicts*.txt`: `source file config changed-index streamcheck-line`. Of
`extras*.txt`: `file distinct=N outdeg=M at=K err=E notes=i:name,...` (TLC's distinct states, the
state graph's maximum outdegree, its last requested event, its error, every TraceKit note).

`self-mutate.py [--no-targeted]` flips one guard of the transcription at a time and reruns the
test (needs only `go`).

The streams and the tools that made them are antithesishq/hashicorp-raft-formalized's (Mozilla
Public License 2.0, `third_party/hashicorp-raft-formalized/LICENSE`).

## Results (2026-11-29)

All 560 fixtures agree with TLC (7 traces, 31 mutations, 500 perturbations: 182 ACCEPTED, 214
REJECTED, 104 ERROR, all absent fields; 22 targeted: 3 VIOLATED, 1 ERROR, 6 ACCEPTED, 12
REJECTED): kind, event (for ERROR too), violated names, TLC's distinct-state count (frontier 1,
maximum outdegree 1) and every note. The Lean transcription (`lean-diff.sh`) agrees with TLC on
all 560.

Self-mutation: 58 mutants; the fixtures but the targeted streams kill 25, the targeted streams 20
more (45). The four snapshot-install streams (`install-below-applied`, `late-apply-wrong-entry`,
`boot-with-replaced-log`, `boot-then-delete-replaced-log`) kill `install-applied`,
`lateapply-entry`, `recovered-junk` and `junk-boot`. The 13 survivors are equivalent given the rest
of the binding:

- `adopt-greater`: StableSet handles value = currentTerm first; `setvoteterm-nil`: no request comes
  from Nil; `storeentries-at-end`: LogStore requires first = Len + 1 already; `fromled-term`:
  implied by the next conjunct, ledLog[t] holding terms <= t; `ledcommit-leader`: acks of term t
  reach only a leader of t; `send-prevote-first`: adding a fact present is no change;
  `track-applied`: lastApplied never decreases but at boot; `pending-choose`: SnapFacts has one
  element unless an undone leader append rewrote ledLog[t]; `deletesuffix-snap`,
  `track-logmatching`: need a conflict inside a committed prefix, behind other guards.
- `install-snap` (M 401 `Len(m.entries) > Len(snap[j])`): implied by M 402 `Len(m.entries) >
  lastApplied[j]`, since lastApplied[n] >= Len(snap[n]) in every state: every write of snap or
  lastApplied keeps it (M 404-405 and B 528-530 set both to the same length; B 549-550 set snap to
  Machine(n, k), of length k, and lastApplied to Max(@, k); B 115, 120 and M 424 set lastApplied to
  Len of the snapshot kept; B 490 only raises lastApplied).
- `efflog` (B 90 `Len(sn) >= Len(l)`): implied by `b >= Len(l)`, since EffLog's `(sn, b)` is
  always a pair `(snap[n], base[n])` of a state the checker reached without a violation (B 133 and 137 the
  current one, B 141-144 and 110-116 the undo's, recorded by Pre, B 72-75), and there base[n] <=
  Len(snap[n]): a step that breaks it is VIOLATED BaseWithinSnapshot (B 710), which ends the check.
- `replaces-firstdiff` (B 526 `FirstDiff(n, m) > Len(snap[n])`): snap[n] is a prefix of log[n]
  (SnapshotWithinLog, B 707) and of chain (SnapshotCommitted, B 708), else the check has ended;
  so a FirstDiff within Len(snap[n]) is a leader's log (ledLog[t], which m.entries is a prefix of)
  differing in a term from a committed prefix: as `deletesuffix-snap`, a conflict inside a
  committed prefix, which the tracked properties (LeaderCompleteness B 694-697, CommitSafety B
  687) flag first. Argued, not tested: no stream was found that reaches it.
