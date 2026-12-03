# AR-11: `bootstrapCrashContract`'s first case below the bootstrap log (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCrashImage.lean`)

Found 2026-12-03 by agent CS-26 of etcd-grove-03 (branch `etcd-crash-t7`, `notes/etcd-crash-t7.md` § "CS-26", not on
`lean`), reported on #50; fix decided by coordinator-E (#50, 2026-12-03T00:50:46Z): put `bootLen ≤ i` back into case 1,
on a small branch off `lean` (AR-11, the class of AR-8 and AR-9: a trusted statement false of Go, made true). Fixed on
branch `ar11-crash-bootlen/2026-12-03`. Earlier reviews of the same law: [c-i2-bootstrap-crash](c-i2-bootstrap-crash.md)
(case 1, 2026-11-24), [c-i2-snapdb](c-i2-snapdb.md) (case 2, 2026-11-25).

## What was false

`bootstrapCrashContract.law` (`CrashInterim.lean`; a law the crash arm of `NewServer` takes, `NewServer.specC`'s
`#HbootC`, not an axiom: no `etc/tcb-baseline.txt` line) quantifies `bootstrapCrashContract`, whose first case
(the backend kept, `σ.b ≤ i ≤ σ.commit`) lost `γ.cl.bootLen ≤ i` in T10 (2026-11-25, "a backend commit can fall
inside the bootstrap batch, or none have happened"), keeping only `γ.cl.bootLen ≤ σ.commit`. Its post `bootOkR`
was not changed with it: it says the restarted cluster's in-memory members are `(restModel (W64 0) γ.boot L).mem`
(`Hmem`, `InvRestart.lean`), whose members start from `memBoot γ.boot` (`restBoot`, `InvRest.lean`: every boot
member) whatever `L`, and that `Members()` returns all of the deployment's `ps` (`Hmembers`).

Go (the fork `upamanyus/etcd`, `etc/goose.py`'s project `etcd`) recovers the members on a restart from the backend's
`members` bucket: `bootstrappedCluster.Finalize` → `cl.Recover` → `UnsafeLoad` → `MustReadMembersFromBackend`
(`server/etcdserver/bootstrap.go:518`, `server/etcdserver/api/membership/cluster.go:258`). The bucket is written only
when a conf change is applied (`AddMember`/..., `cluster.go:403`), and the image's own `imageRestAt γk γ.boot i L D`
says it holds `restBootBk`'s `members ∅` plus the `ccRest` of the first `i` entries. At `i < bootLen` that is only the
first `i` boot members, not `memBoot γ.boot`. (`RaftCluster.Recover.spec` is right: its post is the buckets' members.)

## Witness: the `i = 0` image

A three-member cluster (`bootLen = 3`, three `ConfChangeAddNode` entries). Member 1 starts fresh: raft's first `Ready`
is `Save`d (commit `3 = bootLen`, `σ.b = 0`), and the process crashes before the apply thread's first backend commit
(`MemberCrash.lean`'s B3 note: this image exists). The data directory: a WAL reading back as `σ` with
`σ.commit = 3`, `walReadFacts σ`; a backend with no consistent index (`i = 0`, `encMeta 0 = none`) and an empty
`members` bucket. Case 1's old precondition holds: `σ.b = 0 ≤ 0 = i ≤ 3 = σ.commit`, `bootLen = 3 ≤ σ.commit`,
`uint.nat i = 0` (A-1's disjunct), `imageRestAt … 0 [] D` (the empty prefix), the rest the deployment's. Go's
`bootstrap` returns no error, and the restarted `RaftCluster`'s `Members()` is `{}`; `bootOkR` says it is `ps`, three
members. A program that restarts the member and panics unless `len(Members()) = 3` (the same check a client of the
server's `MemberList` makes) panics in Go, and its triple is provable from case 1 as it was. A timer commit inside the
apply of the bootstrap batch gives `0 < i < bootLen` with a strict prefix the same way.

No proved result rested on the false part: the one instance, `bootstrapAtR_of_crash` (`NewServerRAt.lean`), already
had `bootLen ≤ i` from `bootstrapAtR`; the `i < bootLen` images are under `NewServerCrash.lean`'s `sorry`.

## The fix: before and after (packet item)

A strengthening of case 1's precondition (the post and case 2 unchanged). In `bootstrapCrashContract`'s first
conjunct:

Before:

    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ walReadFacts σ ∧ γ.cl.bootLen ≤ σ.commit ∧
      bootCfgOk cfg ∧ …

After:

    ⌜σ.b ≤ uint.nat i ∧ uint.nat i ≤ σ.commit ∧ γ.cl.bootLen ≤ uint.nat i ∧ walReadFacts σ ∧
      γ.cl.bootLen ≤ σ.commit ∧
      bootCfgOk cfg ∧ …

`γ.cl.bootLen ≤ σ.commit` is now implied (by `bootLen ≤ i ≤ σ.commit`), kept so the change is a pure added conjunct.
Case 1 is then `bootstrapRestartContract`'s premise row with the read facts the caller's, and its post is true: at
`i ≥ bootLen` the bucket holds every boot member (the image's `ccRest` of the bootstrap entries), as the graceful
contract's review found. The one consumer, `bootstrapAtR_of_crash`, passes the new conjunct from `bootstrapAtR`'s
own `γ.cl.bootLen ≤ uint.nat i`. No producer exists (the law is a hypothesis). Docstrings updated:
`bootstrapCrashContract`, the file header of `InvCrashImage.lean`, `bootstrapCrashContract.law`.

## Verdict after AR-11

The `i = 0` witness no longer meets case 1's precondition, so its triple is no longer provable. Case 1 is again the
graceful contract's statement (reviewed sound, [c-i2-bootstrap-crash](c-i2-bootstrap-crash.md)) with the read facts a
premise. Not covered now (CS-26, on S5's case list, coordinator-E): `i < bootLen ≤ σ.commit` (post with the bucket's
prefix membership) and `σ.commit < bootLen` (the first-start branch over a discarded WAL). Not reviewed here: case 2
at `σ.b < bootLen` (CS-26's third point: its post at `j = σ.b` is the same prefix problem unless the snapshot's
index is past the bootstrap log; [c-i2-snapdb](c-i2-snapdb.md) did not consider it).
