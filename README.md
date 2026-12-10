> **Branch `etcd-safe-bootlaw/2026-11-27`: superseded, not for landing (2026-12-10, coordinator-E #84 7582099257).**
> Its raft boot law (`Spec/go_etcd_io/raft/v3/RaftBootFix.lean`, `raftBootFix.law`) models fork `828afc98f`
> (`keepfix-d-term-bbump`, never pinned), whose case (B) raises the term to `max(ciTerm, rt, Term_w+1)`. The pinned
> fork `94728676f` raises only to `max(ciTerm, rt)` and keeps the vote unless the term rises; the approved text (law 3,
> two forms, against lean's `RaftState` without `wcommit`, no `⧗ 1`) is #92 7581960091 / #84 7582078361, to be proved
> on lean by proving-2 (s0). This branch stays for reference (its `bootB_hists`, `Protocol/BootFix.lean`).

This repo contains proofs for etcd using the Grove framework ([paper](https://people.csail.mit.edu/upamanyu/sharma-grove-extended.pdf), [repo](https://github.com/mit-pdos/perennial/)). This is experimental research code and constantly changing. An AI agent can help you understand and navigate the repo.
