---
upstream: reported
checked: 2026-11-30
links:
  - hashicorp/raft#764 issue open: this bug (filed by us, 2026-11-30)
  - hashicorp/raft#603 issue closed: related question (ReadIndex), not this bug
blocks-proof: yes
---
# raft: `VerifyLeader` returns before the leader's FSM has applied the committed entries, so verify-then-read (Consul's order) can return a fresh read and then a stale one

`VerifyLeader` answers once a quorum confirms the leader (at once with one voter), without waiting for
the leader's FSM to apply the entries committed before it, and neither its doc comment nor `Barrier`'s
says so. With the order Consul's consistent reads use (a `Barrier` when a server becomes leader, then
for each read `VerifyLeader`, then the FSM), a read at a server that has just lost leadership can return
a write that the new leader has committed but not yet applied, and a later read at the new leader then
returns the state before it.

**Expected:** hashicorp/raft documents `VerifyLeader` only as checking that the peer is still the leader,
so this is not a broken documented guarantee. Either `VerifyLeader`'s documentation should say that the
FSM may still lag the commit index after it returns (and which order of `Barrier`, read and
`VerifyLeader` gives a linearizable read), or the library should offer a read call that waits for the
FSM to apply the entries committed when it was called (Ongaro's dissertation, 6.4, step 4).

**Impact:** a user that reads its FSM after `VerifyLeader` with a `Barrier` only at the start of the
term (Consul's `consistentRead`, `agent/consul/rpc.go`), in a cluster where a server that is not the
leader can apply entries before the leader does (a slow FSM, a pause). Upstream discussed a related
case in #603, where a maintainer suggested reading before `VerifyLeader`: that order, or a `Barrier`
before every read, avoids this. Present in v1.8.0 and `main`.

**Reproduction:** for upstream, `TestRaft_VerifyLeader_FSMLag` in hashicorp/raft's own `raft_test.go`
(three voters and a leadership transfer; see Upstream draft). Here, `TestVerifyLeaderSingleVoterFSMLag`
in
[`issues/hraft-verifyleader-single-voter-fsm-lag/single_voter_test.go`](hraft-verifyleader-single-voter-fsm-lag/single_voter_test.go)
shows the same with one voter (reached with `DemoteVoter`), where `VerifyLeader` answers without a
round trip, run by [`issues/hraft-harness/run.sh`](hraft-harness/README.md) against
hashicorp/raft@dd4346dbb127 (`main`, 2026-11-23) and v1.8.0 (`0f543c0`), go1.27.3 linux/amd64:

```
$ issues/hraft-harness/run.sh ../raft 5 hraft-verifyleader-single-voter-fsm-lag
hraft-verifyleader-single-voter-fsm-lag: 5 failed, 0 passed
    single_voter_test.go:379: not linearizable: r1 at j (S2) returned "w"; r2 at the leader K (S3, term 3, the only voter), begun after r1 returned, passed every check of readAt (barrier of term 3 applied, VerifyLeader nil, term unchanged) and returned {found:false value:} (K's FSM had not applied W
```

**Cause:** [`verifyLeader`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L966-L975)'s hot path for a quorum of one responds at once, and
the quorum path responds from [`leaderLoop`](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/raft.go#L864-L870) when the votes are counted: neither
waits for `runFSM`. [`VerifyLeader`'s doc comment](https://github.com/hashicorp/raft/blob/dd4346dbb127604c840301273c1441db09728bad/api.go#L928-L930) promises only that the peer is
still the leader.

**Possible fix** (the verification fork): answer `VerifyLeader` through the FSM goroutine once the
entries committed before it are applied ([`raft.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L820-L828),
[one-voter path](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/raft.go#L931-L939), [`fsm.go`](https://github.com/mit-pdos/etcd-grove/blob/277ab76d19b94ddd524619d90fb9f3f02544b466/examples/dsverify/hraft/fsm.go#L228-L230)).

## Proof

yes: the verification fork answers `VerifyLeader` through the FSM goroutine once every committed entry
is applied, on both paths (fork `ea6e596` and `0c7aa12`, `examples/dsverify/hraft/raft.go` and
`fsm.go`); `hraft_nocrash_robust`'s `VerifyLeader` reads need it.

## Notes

On upstream the test fails on the quorum path too (the fork's `ea6e596` is stage 2's fix of the same
lag, dsverify-lab `issues/verify-read-fsm-lag`); this test is the one-voter case the fork's stage 4
found after that fix.

## Upstream draft

The issue text to file: [`hraft-verifyleader-single-voter-fsm-lag/upstream-issue.md`](hraft-verifyleader-single-voter-fsm-lag/upstream-issue.md), first drafted by Nickolai
Zeldovich, revised 2026-11-30 after review. Its regression test, `TestRaft_VerifyLeader_FSMLag` in hashicorp/raft's own `raft_test.go`,
is on branch `repro/hraft-verifyleader-single-voter-fsm-lag` of upamanyus/hashicorp-raft (`8118e39b5d6c`: Nickolai's commit, unchanged); `go test -run '^TestRaft_VerifyLeader_FSMLag$' .` there
fails on `main`. Filed as hashicorp/raft#764 on 2026-11-30.
