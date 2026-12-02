---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: with thrifty replicas, an RMW commits on the fast path with replies whose bases differ, and a recovery commits it with other dependencies

With thrifty replicas (Gryff's NSDI'20 configuration) and four or more replicas, the leader of an
RMW commits on the fast path when its two replies agree on the dependencies but not on the base:
`handlePreAcceptReply` marks a reply unequal only when its base is *newer* than the merged one, so a
reply with an older base counts as equal. A recovery that sees the two pre-accepted copies sees them
differ, rightly concludes the fast path was not taken, and runs phase 1 again, which can add
dependencies: the RMW is committed with two values. TryPreAccept plays no part.

`TestGThriftyFastPathOlderBase` (`../issues/gryff-epaxos-trypreaccept-crash/recovery_test.go`, N = 4,
deterministic) shows it on our fork with no TryPreAccept fix:

```
$ RUN=TestGThriftyFastPathOlderBase issues/gryff-epaxos-trypreaccept-crash/run.sh fork -v
    zz_recovery_test.go:450: instance 3.0: replica 0 committed {cmds [{6 1 7 0}] seq 1 deps [-1 -1 0 -1 0] base {1004 {4 50 0}} status 4 ballot 16}, replica 3 committed {cmds [{6 1 7 0}] seq 0 deps [-1 -1 -1 -1 0] base {1004 {4 50 0}} status 4 ballot 0}
--- FAIL: TestGThriftyFastPathOlderBase (0.02s)
```

The explorer finds it too (`GRYFF_THRIFTY=1`, N = 4, seed 74, with any set of the TryPreAccept fixes
and with `NOTPA`; `notes/epaxos-optimized-quorum-plan.md`, §3).

**Why not an issue:** upstream `faea8bf` fails the same test with an agreement violation, but by
another path (replicas 0 and 1 commit 3.0 at the recovery's ballot with bases 1003 and 1004), not
traced; the fork's own fixes of upstream's recovery (the lab's G-fixes) are what make this path the
first. Move it to `issues/` once the upstream failure is traced.

## Proof

no: our deployment is not thrifty (`gryffnet.go`) and has 3 replicas, where a fast commit needs one
reply. Restoring the optimized fast quorum (thrifty) needs the fast path's equality to compare the
base both ways (a reply is equal only if its base equals the merged base), or EPaxos*'s fast rule
(every reply equal to the leader's initial attributes; `notes/epaxos-optimized-quorum-plan.md`).

## Notes

Found 2026-12-02 by helper h91 of track i76, tracing the explorer's seed 74 with `GRYFF_THRIFTY=1`.
