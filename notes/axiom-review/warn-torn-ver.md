# `txn.WarnOfExpensiveRequest`, `txn.WarnOfFailedRequest`: a torn write of `DowngradeVersionTestRequest.Ver`

2026-12-06, kvscw-r1c (#84; coordinator-E 7457326070, "recorded at the same time" as R1's narrowing of
`proto.MarshalIRR`). Pins: etcd fork `a86c6b48653c` (`etc/goose.py`'s etcd pin, as `examples/go.mod` replaces it),
protobuf-go v1.36.12, zap v1.28.0, Go 1.27.3. Go evidence: `warn-torn-ver-gotest/` (module `warntornver`;
`warn_test.go.txt`, `go.mod.txt`: rename to run; `GOTOOLCHAIN=go1.27.3 go test -v -count=1 -run '^TestWarnTorn$'`),
output `warn-torn-ver-gotest/test-output.txt`. No Lean run: the counterexample's Lean proof is the one sketched for
`MarshalIRR` in `marshalirr-errarm.md` (on branch `p2-a3/2026-12-06`, not yet on `lean`; "Follow-up: the arm on lean", (3)), with the warning in place of `Marshal`.

## Verdict

**FALSE** (the same class as `MarshalIRR`'s, which R1 fixes); **fixed** 2026-12-06 by kvscw-r1a, option (a′) (pre `apply.internalRaftRequestFullIs`; the Go evidence for what it moves: [warn-fix-full-wrapper](warn-fix-full-wrapper.md)), pending the non-author review. Both axioms' pre owns the request as
`∃ rq, apply.internalRaftRequestIs p rq ∗ apply.irrUfIs p rq`; `internalRaftRequestIs` owns nothing of a
`DowngradeVersionTest` request (`presentIs`: only whether the pointer is nil) and not `CompactionRequest.Physical`.
Both warnings call `reqStringer.String()` (`server/etcdserver/txn/util.go:49,98`, evaluated before `lg.Warn`, at any
log level), whose default branch (`api/etcdserverpb/raft_internal_stringer.go`) is `as.Request.String()`: the prototext
of every set field, `Ver` included. A program keeps `Ver`'s points-to, writes it from another goroutine while a
warning formats the request, and the axiom says the warning returns; in Go the formatter reads a torn string header.

## The program and the run

    dv := &pb.DowngradeVersionTestRequest{}
    r := &pb.InternalRaftRequest{ID: 9, DowngradeVersionTest: dv}
    go func() { t := false; for { t = !t; if t { dv.Ver = long /* 64 MiB */ } else { dv.Ver = "" } } }()
    for { txn.WarnOfFailedRequest(zap.NewNop(), time.Now(), &pb.InternalRaftStringer{Request: r}, nil, err) }
    // and WarnOfExpensiveRequest(lg, 0, time.Now().Add(-time.Second), ...): the warning taken

`TestWarnTorn`: 5/5 child runs of each warning die (exit 2, `panic: runtime error: unsafe.String: ptr is nil and len
is not zero`); 5/5 control runs of each, without the writer, return 20000 times. As for `MarshalIRR`, the race is on
a two-word value (a string header), undefined in Go's memory model and no race in the model, where the axiom has no
footprint over `Ver`. A write of `Physical` (one word) changes only the text logged: no failure.

## Exposure and fix

Exposure as `MarshalIRR`'s: every theorem whose trust base has the two axioms. etcd never races here: the warnings
run in `uberApplier.dispatch`'s defers on a request the apply thread decoded, which no other goroutine holds.

The fix is the one R1 applies to `MarshalIRR` (pre `apply.internalRaftRequestFullIs`, which owns `Physical` and `Ver`
read-only), but the warnings are on the applier side: the full predicate must reach `dispatch`, through
`uberApplier.Apply` and the server state's packaged uber-applier contracts (`apply.uberKVC`, `apply.uberAdmC` in
`srvUberOn`), which four server axioms (`EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`,
`etcd_dist.NewPeerHandler_dist`, `etcd_dist.Serve_dist`) assume inside a nested triple's precondition, so the change
makes them claim more (`/shared/tmp/zeldovich-coordinator/kvscw/post-r1.md`, "r1b", option (a′)). Held for that
review; R1 lands without it (option (b′)). Ledger `notes/specs-only/ledger.md`, 2026-12-06, R1's entry.
