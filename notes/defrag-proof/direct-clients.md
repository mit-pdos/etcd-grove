# Defrag and hash checks with concurrent writers

The results are `etcd_dist.etcd_robust_clientList` and
`etcd_dist.etcd_robust_mixed` in
[`MaintRobustLinked.lean`](../../Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/m1/MaintRobustLinked.lean).
To check both and the existing crash result on the build VM, run

```sh
lake build Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintRobustLinked \
           Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.Results
```

## Scope

The list theorem lets any number of generated `RunMaint` programs run
alongside at most one `RunPutGet` and one `RunDurable`. The writers need
disjoint key prefixes. The mixed theorem specializes this to one of each.
Each member runs `serverProg d i`, with the original crash and environment
semantics. All clients call the same members.

The clients initialize their packages and call the workload functions
directly. Their list replaces the deployment's normal client and node
programs. They never call `AuthEnable` or grant leases. The member still
checks the original deployment. `Deployment.directPlan_input` proves that
using an empty workload list to index the internal disk proof leaves
the member's actual input unchanged.

This result concerns safety. A call may fail or lose its reply. There is
no guarantee that a defragmentation completes or that enough members answer
a hash request to make a comparison. The typed deployment dispatcher,
the peer corruption checks and workloads that enable authentication are
outside the direct-client theorem.

## What connects the calls to the member

* Both fresh and restarted members register the same Maintenance table
  and expose the live backend. At a snapshot swap the writer transfers
  the capability for the new backend. The reader of the backend pointer
  has no permission to install a replacement.
* Defragment borrows the current backend under its locks. The temporary
  file and rename permit pass to the disk proof and return on the normal
  path. The two backend algorithms retain the storage error needed by the
  original gRPC error conversion.
* HashKV takes the log and compaction evidence at one store read.
  A cached digest may predate its response header. The proof bounds
  both observations by a committed prefix and compares answers only
  at matching hash and compaction revisions.
* AlarmList proposes an Alarm GET. Apply preserves the log and the
  applier chain. Startup and snapshot recovery retain the empty alarm
  store and GET returns an owned empty reply. No Alarm GET premise
  remains in either crash theorem. Introducing alarm writers would
  require proving the absence of each alarm at its potential source.

The existing `etcd_safe : etcd_robust.spec` remains a separate result.
The direct proof keeps the exact client membership premise. The three Watch
axioms still reach it. See [the fingerprint review](https://github.com/mit-pdos/etcd-grove/issues/98#issuecomment-7895766920)
and [the Alarm GET review](https://github.com/mit-pdos/etcd-grove/issues/91#issuecomment-7895836533)
for the approved changes to existing assumptions.
