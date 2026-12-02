---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---

# gryff: `handleCommitShort` marks a copy committed but keeps its old command and base

`handleCommitShort` (`src/gryff/epaxosrmwhandler.go:1857`) sets an instance's status to COMMITTED from a
`CommitShort` message, which carries no command and no base. A replica whose copy holds an older or
different command (one it pre-accepted from another ballot) would then execute that copy, and two
replicas could disagree on the committed RMW.

**Why not an issue:** unreachable in the deployment, found by code reading (helper h137's review of
milestone G0, `notes/epaxos-optimized-quorum-plan.md` §13.6). A leader sends `CommitShort` only when
`Exec` is false (`bcastCommit`), and the deployment always sets `Exec` to true. The proof's
configuration fixes `Exec` to true.

## Proof

no: `Exec` is true in every run the proof covers. A configuration with `Exec` false would need
`handleCommitShort` to carry the value.
