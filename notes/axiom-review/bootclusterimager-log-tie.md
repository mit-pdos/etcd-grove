# `bootClusterImageR.spec` ties no log to the boot log: false at `L = []` (F12, 2026-12-10)

Found 2026-12-10 by zeldovich-proving-2 (F12 lead #6) while trying to prove (A4) (coordinator-E, #84 7579347796). Same
class as [G12b](g12b-clusterimage-bootlen.md) and as `clusterImageOk_restModel`'s pre-crk-noax statement (ledger
2026-12-05): a membership-image law quantified over a log `L` that nothing ties to the boot log.

## What is claimed

`bootClusterImageR.spec` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterImageR.lean`; a `?` law of the server
`Link`, the hypothesis `h_etcdserver_bootClusterImageR`, and a field of `robust/BootRestartG.lean`'s
`bootRestartG.callees`): for every `i L D` with `imageRestAt γk boot i L D` (`γk.c0 = 0`), `boot.length ≤ uint.nat i`
(G12b), the rest model's peer URLs the boot log's, `srvBootLogOk ps boot`, `id ∈ ps`, `clusterVerLogOk L` and the three
membership buckets tracked, `clusterBuiltR c cfg id cid ⊢ clusterBuiltR c cfg id cid ∗
⌜clusterImageOk (withMemBkts (rbData P D)) (restModel 0 boot L).mem⌝`.

## The counterexample

`L = []`, `boot` the bootstrap log of `ps = [id]` (one `AddNode`), `i = 1`, `D` the buckets of `restModel 0 boot []`
(`restBootBk`, with the meta keys `imageRestAt` asks). Every premise holds:
- `imageRestAt γk boot 1 [] D`: nothing in it relates `i` or `L` to each other or to `boot` (`InvImage.lean:216`:
  the stored index, some term, `bkRestAtNAL` of `restModel c0 boot L`, the auth buckets);
- `boot.length = 1 ≤ 1`; the peer-URL premise is `restModel 0 boot [] = restBoot boot`, whose members ARE
  `memBoot boot`; `clusterVerLogOk []` is vacuous.

The conclusion is false: `restModel 0 boot []`'s members are `memBoot boot` (one member, `restBoot`), while the image's
`members` bucket is `restBootBk`'s, empty; `memBucketsOk`'s first clause asks the member's record under its key.
`clusterBuiltR` is points-tos of a fresh `RaftCluster`, satisfiable (`bootstrapCluster`'s restart arm returns it), so
the entailment is false, not vacuous: every result taking the hypothesis rests on a false premise. G12b's analysis
assumed `L` was the log's first `i` entries; the statement never said so.

## A second hole: the tracked buckets

The premises `P.has membersBI` (and the two others) say only that the buckets are in the table (`P.BT`), not that they
are tracked (`P.RB`). `rbData P D` keeps only `P.RB` buckets, so at a `P` with `P.RB "members" = false`,
`withMemBkts` makes `members` empty and the conclusion fails at every non-empty membership, legitimate `L` included.
The caller passes `d.P` of a `KBReal`, where `schema.kb_RB` gives `RB` of every rest bucket. Fix: premises
`P.RB n = true` for the three (or `P = d.P`).

## The fix (proposed, #84)

What `clusterImageOk_restModel.spec` took at crk-noax: the server's raft log invariant and a committed-log lower bound,
`srvRaftLogInv γr -∗ srvRLogLb γr L` at `γr.pre = []`, `γr.raft.boot = boot`, with the conf-change premises
(`ccWideOk`, `ccBootOk` within the boot length) and `L.length = uint.nat i`. Then the statement is a pure lemma of the
image (`restModel_clusterImageOk`, `ClusterImageRest.lean`, after `srvRLogLb_prefix`), proved, and the hypothesis goes.
With F12's (A) the conclusion is at `restModelAt 0 boot (min (uint.nat i) boot.length) L` and G12b goes too
(`srvRLogLb_prefix`'s second case, `L` a prefix of the boot log, is the boot window).

## What was done (approved #84 7579604207; landed separately, before F12)

The hypothesis is **retired**, not restated: `bootClusterImageR.spec` and its `Link` hypothesis are deleted. The restart
branch (`bootstrapRestartBranch`, `robust/BootRestartG`) derives `Finalize`'s image tie itself, `image_clusterImageOk`
(`BootClusterImage.lean`): the image's three membership buckets are the rest model's (`bkRestAtNAL`, tracked by the
`KBReal`'s parameters, `schema.kb_RB`), given that the rest model's own buckets are an image of its members. That fact is
a new conjunct of every restart contract's pure premise (beside `clusterVerLogOk`, the pair `Hcv`: `bootstrapCrashContract`,
`bootstrapRestartContract`/`bootstrapAtR`, `bootstrapCrashContractK`, `bootRestartS`, the restart-branch specs), so the
contracts claim less. Their one producer, `NewServerR` (the graceful restart, both snapshot cases), proves it by
`restart_clusterImageOk` from `srvRaftLogInv ⟨γ, [], 0⟩` and `srvRLogLb ⟨γ, [], 0⟩ A` (`pre = []`, `ai0 = 0`, `i = |A|`,
`bootLen ≤ i`), which it already held for `restart_imageConf`. The crash contracts have no producer on `lean` (their
consumers take them as hypotheses: `bootRestartK.law`'s `Bt`, `hCrashC`).
