---
upstream: none
checked: 2026-12-22
links:
  - etcd-io/etcd#22852 issue open: related, the errors of a forwarded MemberPromote, not the retry rate
blocks-proof: no
---

# etcdserver: MemberPromote retries its forwarded request in a tight loop while the leader answers with an error

A member that forwards a `MemberPromote` request to the leader sends it again at once, with no pause, for as
long as the leader answers with an error other than the three it recognizes. Seen on a stopped server that
still names itself leader: it forwarded to itself about 11000 times in 2 s, until the request's deadline.

**Why not an issue:** seen once in five runs of an experiment that calls a stopped server directly; no test of
its own on a serving cluster.

**How** (etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1): the loop of
[`EtcdServer.PromoteMember`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/etcdserver/server.go#L1477-L1492) returns early only for
`ErrLearnerNotReady`, `ErrIDNotFound` and `ErrMemberNotLearner`, and sleeps only while there is no leader.

## Proof

no: performance; the loop ends with the request's context.
