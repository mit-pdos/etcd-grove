---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with six or more replicas, the first read-modify-write crashes its replica

A Gryff deployment with six or more replicas loses its replica at the first read-modify-write. The
replica that coordinates the RMW panics with `index out of range [5] with length 5`, and the client
gets no answer. Reads and writes are not involved. This uses the default RMW handler (`epaxos`).

**Expected:** a deployment of any size the master accepts (`master -N`) should serve
read-modify-writes. Otherwise the master or the server should refuse more than five replicas.
Neither the [README](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/README.md)
nor the flags give a limit.

**Impact:** any deployment with N >= 6 replicas and the default `-rmwHandler epaxos`, from the first
CAS. Five replicas or fewer are not affected. Found at `faea8bf` (`master`, the NSDI'20 artifact).

**Reproduction:** `TestEPaxosRMWReplicas` in
[`issues/gryff-epaxos-rmw-six-replicas-panic/replicas_test.go`](gryff-epaxos-rmw-six-replicas-panic/replicas_test.go),
copied into `src/lintest` at matthelb/gryff@faea8bf, go1.26.0 linux/amd64 (GOPATH mode). For N = 5 and
then N = 6, the test starts `bin/master -N n` and n `bin/server -t -exec -dreply -proxy`. It then sends
one `CompareAndSwap` through replica 0 and checks the servers' output for a panic:

```
$ GO111MODULE=off GOPATH=$PWD/../.. go test -run TestEPaxosRMWReplicas -count=1 -v .
=== RUN   TestEPaxosRMWReplicas
    replicas_test.go:127: 5 replicas: the CAS was answered
    replicas_test.go:121: 6 replicas: a replica panicked on the first CAS (server-1.log): panic: runtime error: index out of range [5] with length 5
--- FAIL: TestEPaxosRMWReplicas (31.19s)
FAIL
```

The stack trace in the replica's log:
`gryff.(*EPaxosRMWHandler).startPhase1 ... src/gryff/epaxosrmwhandler.go:1030`. The servers run with
`GODEBUG=asyncpreemptoff=1`, for the reason given in
[`gryff-sdp-rmw-concurrent-cas-both-succeed.md`](gryff-sdp-rmw-concurrent-cas-both-succeed.md)
(`server.go` exits on any signal, the runtime's SIGURG included).

**Cause:** the EPaxos RMW handler keeps an instance's dependencies in arrays of a fixed size,
[`const DS = 5`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L21).
These are `[DS]int32` in the instance, the messages and `CommittedUpTo`, and `[5]int32` in
`gryffproto`. The handler indexes them by replica id for every `q < N`, for example
[`deps[q] = -1`](https://github.com/matthelb/gryff/blob/faea8bf494c472d66f98c3701cd88b7c472c374f/src/gryff/epaxosrmwhandler.go#L1030)
in `startPhase1`. The same pattern is in `updateAttributes`, `mergeAttributes`, the PreAcceptOK
handler's `committedDeps` loop and the executor. So N >= 6 indexes past the end. The
repository's EPaxos package has the same constant (`src/epaxos/epaxos.go:22`).

## Proof

no: our deployment's `WellFormed` requires exactly 3 replicas (`examples/dsverify/gryff/examples/gryffnet/deployment.go`,
`NReplicas`, on the gryff branch). This limit is the code's real maximum: generalizing the proof can
reach N = 5 and no further (`notes/gryff-general-plan.md`).

## Fix

Not written. Either size the dependency arrays by N (slices, with the codecs changed to match) or
refuse N > DS in `NewEPaxosRMWHandler` (or in the master).

## Notes

Found 2026-12-02 by helper h63 of track i76, while confirming the replica range for gryff's
generalization. It was first seen on our fork's deployment test (`examples/dsverify/gryff/examples/gryffnet`,
`TestDeployment` with `NReplicas` = 6: `epaxosrmwhandler.go:1118`, the fork's line for the same
statement), and then on upstream with the test above.
