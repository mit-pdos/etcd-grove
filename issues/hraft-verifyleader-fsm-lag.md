---
upstream: reported
checked: 2026-12-08
links:
  - hashicorp/raft#764 issue open: this bug (filed by us, 2026-11-30, as hraft-verifyleader-single-voter-fsm-lag; its upstream test, TestRaft_VerifyLeader_FSMLag, is this quorum case with three voters)
  - hashicorp/raft#603 issue closed: related question (ReadIndex; a maintainer recommends Barrier, read, VerifyLeader), not this bug
blocks-proof: yes
---
# raft: with several voters, `VerifyLeader` returns before the leader's FSM has applied the committed entries, so a verify-then-read misses a write another read has returned

`VerifyLeader` answers once a quorum confirms the leader, without waiting for the leader's FSM, which
can lag its commit index. A new leader j can have committed a write W that another server applied and
returned to a read, while j's own FSM has not applied it; a read at j after `Barrier` (at the start of
its term), `VerifyLeader` and a term check then returns the state before W. The quorum case of
[`hraft-verifyleader-single-voter-fsm-lag`](hraft-verifyleader-single-voter-fsm-lag.md) (one root cause;
the fork fixed this case first, `ea6e596`, and the one-voter path later, `0c7aa12`).

**Reproduction:** `TestVerifyLeaderReadFSMLag` in
[`issues/hraft-verifyleader-fsm-lag/readlag_test.go`](hraft-verifyleader-fsm-lag/readlag_test.go)
(3 voters), run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against
hashicorp/raft@dd4346dbb127 (`main`, 2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64,
2026-12-08 (5 of 5 fail on each; 5 of 5 pass on the fork):

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-verifyleader-fsm-lag
hraft-verifyleader-fsm-lag: 5 failed, 0 passed
    readlag_test.go:379: not linearizable: r1 at K (S3) returned "w"; r2 at the leader j (S2, term 3), begun after r1 returned, passed every check of readAt (barrier of term 3 applied, VerifyLeader ni
```

## Proof

yes: the verification fork answers `VerifyLeader` through the FSM goroutine once every committed entry is
applied (fork `ea6e596`,
[`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/raft.go#L820-L828),
[`fsm.go`](https://github.com/mit-pdos/etcd-grove/blob/903467386cacdf71eba757c30f51754d98b7e2dd/examples/dsverify/hraft/fsm.go#L228-L230)).

## Notes

From dsverify-lab `examples/hraft/proof/issues/verify-read-fsm-lag.md` (stage 2; the test ported
unchanged but for the harness's import paths). Already covered upstream by #764, whose regression test
is this case.
