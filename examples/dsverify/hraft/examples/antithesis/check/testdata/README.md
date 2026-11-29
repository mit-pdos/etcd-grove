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

All 556 fixtures agree with TLC (7 traces, 31 mutations, 500 perturbations: 182 ACCEPTED, 214
REJECTED, 104 ERROR, all absent fields; 18 targeted: 3 VIOLATED, 1 ERROR, 4 ACCEPTED, 10
REJECTED): kind, event (for ERROR too), violated names, TLC's distinct-state count (frontier 1,
maximum outdegree 1) and every note.

Self-mutation: 58 mutants; the fixtures but the targeted streams kill 25, the targeted streams 16
more (41). The 17 survivors: equivalent given the rest of the binding (`adopt-greater`: StableSet
handles value = currentTerm first; `setvoteterm-nil`: no request comes from Nil;
`storeentries-at-end`: LogStore requires first = Len + 1 already; `fromled-term`: implied by the
next conjunct, ledLog[t] holding terms <= t; `ledcommit-leader`: acks of term t reach only a
leader of t; `send-prevote-first`: adding a fact present is no change; `track-applied`:
lastApplied never decreases but at boot; `pending-choose`: SnapFacts has one element unless an
undone leader append rewrote ledLog[t]; `deletesuffix-snap`, `track-logmatching`: need a conflict
inside a committed prefix, behind other guards), and snapshot-install paths no stream reaches
with a fault (`install-applied`, `install-snap`, `lateapply-entry`, `recovered-junk`, `efflog`,
`replaces-firstdiff`, `junk-boot`): review against the cited lines, or targeted install streams
(follow-up).
