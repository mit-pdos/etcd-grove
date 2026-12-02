---
upstream: none
checked: 2026-12-02
links: []
blocks-proof: no
---
# gryff: a recovery's TryPreAccept carries the recovering replica's last PreAccept, not the recovered RMW

`bcastTryPreAccept` fills the package's TryPreAccept buffer `tpa` and then sends the PreAccept
buffer `pa` (`args := &pa`, `src/gryff/epaxosrmwhandler.go:754` in our fork, `:670` at upstream
`faea8bf`). That buffer holds whatever PreAccept the replica last sent, or zeros if it never sent
one, and it is encoded as a `gryffproto.PreAccept` under the TryPreAccept code. Once the receiver
decodes the type the run loop expects (the fix of
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md)), it pre-accepts or
refuses an unrelated instance. Its reply goes to whatever leader that buffer names. With four or five
replicas this crashes replicas: in our schedule explorer, with every other fix of
`fork-fixes.patch` applied (`FIXES` without F2), 79 of 3000 runs at N = 4 and 190 at N = 5
dereferenced a nil reply writer (`replyTryPreAccept` to a replica id from the stale buffer). Another 59
and 160 runs indexed an empty command (`tpa.Command[0]` in `handleTryPreAccept`).

**Why not an issue:** no upstream test can reach it apart from
[`gryff-epaxos-trypreaccept-crash`](../issues/gryff-epaxos-trypreaccept-crash.md). Every TryPreAccept
crashes its receiver at the type assertion first, so this needs that fix applied
(`FIXES=F1,F3,F4,F5,F6,F7,F9,F10,F11 GRYFF_N=4 GRYFF_SEED=10 RUN=TestGSeed
../issues/gryff-epaxos-trypreaccept-crash/run.sh fixed`).

## Proof

no: dead at N = 3, the replica count `WellFormed` fixes today. It must be fixed (F2 of
`../issues/gryff-epaxos-trypreaccept-crash/fork-fixes.patch`: `args := &tpa`) before step 3 of
`notes/gryff-general-plan.md`.

## Notes

The dsverify lab's Gryff review found it by reading (its G6); its stress runs hit it. Found again
2026-12-02 by helper h74 of track i76 (plan step 0).
