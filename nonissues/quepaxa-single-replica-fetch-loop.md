---
upstream: none
checked: 2026-12-01
links:
blocks-proof: no
---
# quepaxa: a single replica never fetches a batch (its getRandomClient loop is unreachable); epochs of one slot stop client batches after slot 2N

`getRandomClient` (dedis/quepaxa@bd16e25, `replica/src/proposer.go:136-142`) draws replica names until
it finds one that is not the caller, so with one replica (`N` = 1) a fetch would spin forever. But a
single replica never fetches: a replica fetches a decided batch only when it is missing from its batch
store (`updateStateMachine`, `proxysmrhandler.go`), and every batch a proposer proposes, the epoch
summaries included, goes to the recorders in full (`handleProposeRequest`, `ClientBatches:
prop.getProposeClientBatches(...)`, `proposer.go:386`), whose `ProposerMessage` handler adds them to
the shared store (`recorder.go:289`). With one replica every decided batch was proposed by its own
proposer to its own recorder, so it is in the store. (Until 2026-12-01 this file said the opposite,
that a single replica spins fetching its own epoch summary; that was wrong, below.)

What the fork's `TestDeployment` showed instead (1 of 40 operations answered by a 1-replica deployment
with epochs of one slot) is a different liveness limit, at every `N`: in leader mode 2,
`proposeToIndex` proposes the previous epochs' summary in place of client batches at the first slot of
every epoch from epoch `2N` on (`isBeginningOfEpoch`, `proxymabhandler.go:192-202`;
`proxyclienthandler.go:152-154`), and with `--epochSize 1` every slot is an epoch's first: from slot
`2N` on only summaries are proposed, and no client request is answered after the first `2N - 1`
slots (1 of 20 to 100 operations answered by 1 replica, 3 by 2, 2N - 1 by N in general, with the
summary-execution fix or not).

**Why not an issue:** the fetch loop is unreachable (the store already holds every batch a single
replica decides); the epoch-size-one stall is liveness only (no crash, no wrong answer: the clients'
later requests go unanswered, which the driver counts as unknown) in a configuration upstream never
uses (`--epochSize` defaults to 100, and upstream with `--epochSize 1` crashes earlier on a division by
zero, `issues/quepaxa-epoch-summary-few-replicas-panic.md`, "Notes").

## Proof

no: the proof is of safety and no-panic (`quepaxa_robust`); a replica that stops answering only leaves
operations unanswered.

## Notes

- Measured 2026-12-01 (helper h61) on the fork (`examples/dsverify/quepaxa`, the epoch-summary fix
  applied) with `TestDeployment`, 1 and 2 servers in fixed configurations (`QPNET_CONF=M,1,E,15000`,
  server modes 0 and 1, epochs of 1, 2, 3, 5 slots; 16 runs each), with and without a change that
  stores the proxy's own summary batch in its store when proposing it (`proposePreviousEpochSummary`,
  the fix this file once proposed): no difference. One server, operations answered with / without
  the change: epochs of 1, 4/220 and 4/300 (1 per run); of 2, 137/320 and 119/280; of 3, 186/280 and
  156/240; of 5, 214/260 and 83/100. Two servers: epochs of 1, 3 per run in both. A goroutine dump of
  a stalled 1-replica server (epochs of 1) shows no goroutine in `getRandomClient` or
  `handleFetchRequest` and no CPU used, with or without the change. So the change was not applied to
  the fork.
- With a random configuration (`choose`: epochs of 1 to 5 slots), 21 runs of 1 to 7 servers, every
  history linearizable, no machine ended: 919 of 1300 operations answered, the runs with epochs of
  one slot answering `2N - 1` per run.
