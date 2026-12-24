# Do the axioms that reach `rafthttpInit` read rafthttp's timeouts?

Coordinator-E's condition on making `ConnReadTimeout` and `ConnWriteTimeout` `startCell`s (#102, comment 8039245368): ten axioms take
rafthttp's package fact, which now lets `main` store the two variables until its start is over, so none of their Go bodies
may load either while it runs. The ten are about six functions: `leaseTimeToLive` has two axioms and `bootstrap` four.

- **Tool:** `etc/global-readers` (what it does and does not see: the header of `main.go`; self-test: `go test`).
- **Run:** `etc/global-readers/run-rafthttp-timeouts.sh [k8s|etcdmain] [-plain]`, at the pins of `examples/go.mod`, go1.27.3 (2026-12-24).

| program | calls of func parameters | loads reached from the six functions | output |
|---|---|---|---|
| today's, `examples/etcd` | by caller | **none** | `today.txt` |
| today's, the members with `examples/k8s/dist` (a Go module of its own) | by caller | **none** | `k8s.txt` |
| `examples/etcd` | VTA only | one, from `monitorClusterVersions` only | `today-plain.txt` |
| `examples/etcd` with etcd's own main (`etcdmain`) | by caller | none directly; **one through a pointer, from all six** | `etcdmain.txt` |
| the same | VTA only | both of the above | `etcdmain-plain.txt` |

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
