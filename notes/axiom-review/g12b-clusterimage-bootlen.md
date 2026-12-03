# G12b: the `?` law `bootClusterImageR.spec` at a prefix image (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterImageR.lean`)

Found 2026-12-03 by etcd-grove-03 (#50 7386432768); fix approved by coordinator-E (#50, 17:25) as G12b, with G12c
(provisional, asked on #50) to make it passable. Fixed on branch `s6-torn/2026-12-03` (`notes/bootstrap-restart-s6.md`,
Packet (S6)). The same class as [AR-11](ar-11-crash-bootlen.md): a trusted statement false of Go below the bootstrap log.

## What was claimed

`bootClusterImageR.spec` (G12, a `?` law of the server Link, a hypothesis of the results that reach it, not an axiom:
no `etc/tcb-baseline.txt` line) says: for any `i` with `imageRestAt γk boot i L D` (at `γk.c0 = 0`, the rest model's
members the boot log's, `id ∈ ps`, the log's cluster requests accepted), the image's tracked membership buckets
(`schema.withMemBkts (rbData P D)`) hold `membership.clusterImageOk` of the rest model's members
`(restModel 0 boot L).mem`, which start from `memBoot boot`: every boot member.

## What the image holds

`imageRestAt γk boot i L D`'s `bkRestAtL` says the membership buckets are `restBootBk`'s (`members` empty) plus the
`ccRest` of the log's first `i` entries: the members of the conf changes applied so far (`{}` at `i = 0`). Go recovers
the restarted cluster's members from exactly those buckets (`Finalize` -> `cl.Recover` -> `MustReadMembersFromBackend`,
`server/etcdserver/api/membership/cluster.go:258`). At `i < boot.length` the buckets miss boot members the
conclusion claims.

## The reachable run

A three-member cluster (`boot.length = 3`). Member 1 starts fresh, raft's first `Ready` is `Save`d (the WAL's commit
`3`), and the process crashes before the apply thread's first backend commit: the backend's stored index is `0` and
its `members` bucket is empty. Its image meets `imageRestAt γk boot 0 L D` with every other premise of the law, and the
law's conclusion claims `clusterImageOk` of all three members over empty buckets. The law quantifies over every `i`,
so as a statement it was false at this image. The crash contract's first case already excludes the image (AR-11's
`bootLen ≤ i`); its second case built the cluster from a snapshot database at `j = σ.b` with no bound on `σ.b`
against the bootstrap log.

## Why it was latent

`memBucketsOk` (inside `clusterImageOk`) is opaque: no proof could derive a contradiction from the false instance, and
the law's two call sites happened to sit at images past the bootstrap log only in the first case (AR-11). Once
`memBucketsOk` is defined over the buckets (`notes/recover-proof.md`'s route) the false instance would be provable
false.

## The fix

- `bootClusterImageR.spec` takes `boot.length ≤ uint.nat i` (G12b).
- `bootstrapCrashContract.recover` takes `γ.cl.bootLen ≤ σ.b` in its pure premise (G12b); `.kept` already has AR-11's
  `γ.cl.bootLen ≤ uint.nat i`.
- Both cases take `γ.cl.bootLen = γ.boot.length` (G12c): the contract's bounds are over the cluster's sealed
  `bootLen`, the law's over the server's `γ.boot`; the crash image's producer has the equation from `srvClusterOk`'s
  J8b conjunct (`SrvRaftLog.lean:957`).
- The cores (`bootstrap.specRestartBranchAt`/`specRestartRecoverAt`) take both and pass the law its premise at `i`
  and at `j = σ.base.index'`.

Newly excluded: a snapshot inside the bootstrap batch (`σ.b < bootLen`) in the second case, on S6's list of later
cases beside AR-11's two.
