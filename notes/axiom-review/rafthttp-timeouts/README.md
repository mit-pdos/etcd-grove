# Do the axioms that reach `rafthttpInit` read rafthttp's timeouts?

Coordinator-E's condition on making `ConnReadTimeout` and `ConnWriteTimeout` `startCell`s (#102, comment 8039245368): ten axioms take
rafthttp's package fact, which now lets `main` store the two variables until its start is over, so none of their Go bodies
may load either while it runs. The ten are about six functions: `leaseTimeToLive` has two axioms and `bootstrap` four.


**Decision (coordinator-E, #102 comment 8041764471): the ten axioms are approved for today's programs only.**

**OPEN OBLIGATION, before any top-level theorem runs etcd's own main over these axioms.** The packet that first proves etcd's main over them must
settle, mechanically and not by reading, both ways main's flag values reach the two variables:
- the **load**: `(*flag.durationValue).String`, called by `fmt` on a flag value;
- the **store**: `(*flag.durationValue).Set`.

Either show that none of the six functions can format or set one of main's flag values, or give those values their own `startCell` discipline. Until
then no top-level theorem may run etcd's main over these axioms.

**Settled mechanically, 2026-12-28 (p2-rafttimeouts), for review by coordinator-E: `flags.md`.** `etc/global-readers -carriers`
(`run-rafthttp-flags.sh`, in `etc/gates.sh`) finds that none of the six functions holds a flag set, flag or flag value, nor loads or stores
either variable, with etcd's main in the program; every control is reported. It rests on one assumption (`reflect.TypeOf` keeps only the
dynamic type) and one cut (`Main` never runs cobra's `rootCmd`, proved by `etcdmain.Main.wp_proof`); `flags.md` says what it does not cover.

- **Tool:** `etc/global-readers` (what it does and does not see: the header of `main.go`; self-test: `go test`).
- **Run:** `etc/global-readers/run-rafthttp-timeouts.sh [k8s|etcdmain] [-plain]`, at the pins of `examples/go.mod`, go1.27.3 (2026-12-24).

| program | calls of func parameters | loads reached from the six functions | output |
|---|---|---|---|
| today's, `examples/etcd` | by caller | **none** | `today.txt` |
| today's, the members with `examples/k8s/dist` (a Go module of its own) | by caller | **none** | `k8s.txt` |
| `examples/etcd` | VTA only | one, from `monitorClusterVersions` only | `today-plain.txt` |
| `examples/etcd` with etcd's own main (`etcdmain`) | by caller | none directly; **one through a pointer, from all six** | `etcdmain.txt` |
| the same | VTA only | both of the above | `etcdmain-plain.txt` |
| the same, with `-carriers` and `-var-stores` (`run-rafthttp-flags.sh`, 2026-12-28) | by caller | **none**, and no store | `flags.txt` |

Every control (functions known to read the variables) is reported in each run.

**The load VTA alone reports** (`today-plain.txt`): `monitorClusterVersions` calls `EtcdServer.GoAttach(f)`, which runs `f`, and VTA lets `f` be
every function any caller passes, `Start`'s `adjustTicks` included, which reads `ConnReadTimeout`. The rule "by caller" follows what the reached
callers pass. It is general (`main.go`'s header) and names no function; `EtcdServer.Start`, which does pass `adjustTicks`, is still reported.

**The load with etcd's main:** `embed`'s `AddFlags` gives the variables' addresses to `flag.DurationVar`, which keeps them as `*flag.durationValue`s. That
type has a `String` method, which reads the variable, and `fmt` calls `String` on what it formats. The analysis cannot tell which
values reach `fmt` from which caller, so every function that formats anything may read them. In a real run this takes one of the six functions
formatting one of `main`'s flag values. By reading, none has one; that is not a mechanical result.

**Not seen by the tool:** loads and calls through reflection, `unsafe`, assembly and `linkname`. The reached functions that make calls by
reflection are listed in the outputs, under each function; what those calls run is not followed.

## Which axioms reach the changed facts, and at which sign

`etc/polwalk.py startCell startInv startOver rafthttpInit transportInit zapLoggerOk`, run twice with the same table: over `p2-su-next`'s 324 axioms, and over
`p2-su-part2/2026-12-24` on lean `ef9dc630cb3` (2026-12-24), its self-test passing (16 cases). 18 axioms reach one of them.
`-`: received (a precondition); `+`: claimed; `±inv-`: in the body of an invariant that the axiom receives, so that it may be opened and must then be restored;
`±inv+`: the same of an invariant it provides. `zapLoggerOk` is not changed on this branch; its column is for the review of the zap change.

| axioms | `rafthttpInit`, `startCell` | `startInv` | `startOver` | `transportInit` | `zapLoggerOk` |
|---|---|---|---|---|---|
| `leaseTimeToLive.implOk`, `implOk_peerProto` | - | ±inv- | -, ±inv- | - | +, -, ±inv-, ±inv+ |
| `monitorClusterVersions.implOk` | - | ±inv- | -, ±inv- | - | +, - |
| `monitorStorageVersion.implOk` | - | ±inv- | -, ±inv- | - | +, -, ±inv- |
| `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist` | - | ±inv- | ±inv- | +, - | +, -, ±inv+ |
| `addPeerToProber.implOk`, `logUnaryRequestStats.implOk` | - | ±inv- | ±inv- | - | - |
| `NewBackendQuota.wp_proof` | | | | - | - |
| `NewTimeoutTransport.implOk` | | | | - | |
| `AuthInfoFromTLS`, `newTokenProviderJWT`, `ReleaseSnapDBs`, `SaveDBFrom`, `WarnOfExpensiveRequest`, `WarnOfFailedRequest` (`.implOk`) | | | | | - |

**Does an axiom that receives `startInv` restore it?** The question is for the ten axioms of this note, about six functions. The invariant holds the two variables'
points-to, so a body breaks it only by storing one of them, and uses it only to load one. Loads: above. Stores, by a text search of etcd's and the
examples' Go code, tests excluded: `etcdmain`'s `config.parse` assigns both (`config.go:181`, `:185`), and `embed`'s `AddFlags` gives their addresses to package
`flag` (`config.go:631-632`). Neither is in today's programs, which therefore have no store. With etcd's own main, `config.parse` also loads both
(`:180`, `:184`), so the tool would report it if one of the six functions reached it: it is reached from none (`etcdmain.txt`). What is left is a store
through a `*flag.durationValue`, as for the load above: open in the same way.
