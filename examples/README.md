# The examples

Programs over the verified code, each with a Go test and (most) a closed Lean result: an adequacy
theorem (`<name>_adequate`: a run never panics, under the result's premises) and its consequence
(`<name>_safe`, or `_porcupine_safe`: the checks the program makes hold). One Go module
(`go.mod`), except `raft/kvwitness`, `bbolt/bank`, `k8s/*` and `lib/lintest`, which have their own. Their
proofs mirror the paths: `{Spec,Proof}/github_com/mit_pdos/etcd_grove/examples/<dir>/`, the
results in its `Results.lean`, the Lean namespace `<layer>_<dir>` (`etcd_cache`).

Moved here from a flat `examples/` on 2026-11-03 (`notes/examples-layout-plan.md`, with the old
names).

## `raft/`: applications on raft (`go.etcd.io/raft/v3`)

| dir | was | what it is | headline result |
|---|---|---|---|
| `raft/kv` | `kv` | a minimal replicated key-value store (Put, Get, Append through the log), checked by porcupine | – (retired 2026-11-24: `kvraft_robust` and kvraft-udp subsume it; the directory with it, at `33f981390b`) |
| `raft/kvreconf` | `kvreconf` | the store with snapshots, configuration changes, a lossy network, leadership disruptions, reads by read index | – (retired 2026-11-24: `kvraft_robust` and kvraft-udp subsume it; the package stays, translated into `KvRaft/`, whose store proofs stand on its) |
| `raft/kvdurable` | `kvdurable` | `kvreconf` made durable: replicas crash and restart from their files | – (retired 2026-11-24: `kvraft_robust` and kvraft-udp subsume it; the directory with it, and `raft/kvdurablenoax`, its axiom-free twin in `RaftNoAx/`, at `33f981390b`) |
| `raft/kvfile` | `durablekv` | `kv` made durable in one file per replica (translated, not yet proved) | – |
| `raft/kvwitness` | `kvwitness` | `kv` with a witness replica (raft with witness support; the part `RaftWitness/`) | `raft_kvwitness_porcupine_safe` |

## `etcd/`: etcd's server and client

| dir | was | what it is | headline result |
|---|---|---|---|
| `etcd/putget` | `putget` | one member, a Put and a Get of its key | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/putget3` | `putget3` | `putget` on a three-member cluster | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/compacted` | `putgetc` | `putget` with the auto-compactor on | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/compactwatch` | `compactkv` | rounds of Puts and watches under compaction pressure | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/restart` | `restart3` | `putget3` with a member stopped and restarted on its data directory | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/watch` | `watchkv` | a prefix watch against concurrent writers: every Put is seen, in order | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/cache` | `cachekv` | `watch` read through etcd's cache, its `Get` and progress notifications checked | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/lease` | `leasekv` | the client's lease reads (`Leases`, `TimeToLive`) | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/leasegrant` | `leasegrant` | Go tests grant long-lived leases and check the listing at one and three members. The cluster test also checks failed grants. | Go tests only. Expiry between Grant and Leases makes an unconditional listing guarantee invalid. |
| `etcd/leaseexpiry` | -- | a lease of the minimum TTL granted, polled until not found, then listed: the listing does not have it | – (retired 2026-11-21: `etcd_leaseexpiryN_safe`) |
| `etcd/auth` | `authkv` | authentication: users, roles, permissions, tokens | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/txnlin` | `linkvtxn` | porcupine over the KV API with transactions, as etcd's robustness tester drives it | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/partition` | `linkv3p` | `txnlin` on three members under network partitions, and a watch | – (retired 2026-11-21: the single-process `etcd_safe`, itself retired 2026-11-22, tag `single-process-final`) |
| `etcd/authlease` | – | checks permissions on leased keys, including when leases expire | `authlease_Main` (function proof) |
| `etcd/leasecatchup` | – | a member catches up by snapshot. If it omits its original lease, a fresh grant orders a second check at another member | `leasecatchup_Main` (function proof) |
| `etcd/all` | – | the in-process restart drivers `restartN` and `restart1` on separate clusters | `etcd_restart_safe_single_process` |
| `etcd/dist` | – | distributed workloads with member crashes and restarts | `etcd_safe` (`etcd_robust.spec`) |
| `etcd/bugs` | `etcdbugs` | reproductions of bugs found (`issues/`); not translated | – |

In `etcd/dist`, the `leaseExpiry` workload polls each member for a lease it granted.
After a listing omits the lease, a subsequent successful listing must also omit it.
`leaseExpiry` and `leaseCatchup` can run together, optionally with `leaseRead`.
Both exclude workloads that write keys. The token provider requires a single workload,
either `auth` or `authLease`. In the standalone `authlease`
test, `TestMainRun/expiry` checks that expiry removes a leased key and that the next
listing omits its lease.

### Running the distributed backup check

`TestBackupProcesses` runs PutGet and Backup against one voter with authentication
off. It checks that both clients ran and that the backup client produced a
snapshot, a comparison copy, and a restored database. Run it from the repository
root on a disk-backed checkout with room for all three files and the member's WAL.

```sh
mkdir -p .lake/backup-test-tmp
env -u HTTP_PROXY -u HTTPS_PROXY -u http_proxy -u https_proxy -u ETCD_VERIFY \
  TMPDIR="$PWD/.lake/backup-test-tmp" DIST_RUN=1 \
  go -C examples test -race -count=1 -v -run '^TestBackup' ./etcd/dist
```

Use a disk-backed `TMPDIR` for mixed workloads too, especially Backup with
Durable. The backup path under `/tmp` links into the test work directory.
A small or busy tmpfs can run out of space during restore. After Save succeeds,
the checker treats any restore error, including `ENOSPC`, as a test failure.

## `k8s/`: Kubernetes over etcd

| dir | was | what it is | headline result |
|---|---|---|---|
| `k8s/etcd3` | `k8setcd3` | porcupine over Kubernetes' etcd3 storage backend, on `k` members under partitions (`MainPartition`, run by `k8s/all`) | – (its closed theorems retired 2026-11-20: `k8s_safe`) |
| `k8s/daemonset` | `k8sdaemonset` | a DaemonSet controller over an API-server model | – |
| `k8s/authz` | – | Kubernetes' conditional authorization (KEP-5681, the fork github.com/luxas/kubernetes `c67a81026c8b`, with three `%v` of a slice spelled out byte-identically: github.com/upamanyus/kubernetes `goose-lean-authz-fmt2`) as kube-apiserver runs it: phase 1 (`ConditionsAwareAuthorize`) and phase 2 (`EvaluateConditions`) of a union of leaf authorizers that behave arbitrarily, including lying in phase 2; `Main` panics if phase 2 returns an unknown decision or one phase 1 excluded (projects `k8s-authz`, `k8s-authz-driver`) | `k8s_authz_safe` (`k8s_authz_robust`) |
| `k8s/compactor` | – | Kubernetes' etcd compactor as API servers run it: five API servers (three compactors of their own, two sharing one) and a writer on one member compacting only at its clients' requests (K3, K4 of `notes/k8s-compactor-plan.md`), and on three members under network partitions, any schedule (`MainPartition`, K6; run by `k8s/all`) | – (its closed theorems retired 2026-11-20: `k8s_safe`) |
| `k8s/all` | – | the two at once in one process: `k8s/etcd3`'s `MainPartition` on `k` members and `k8s/compactor`'s on three more, under two partition schedules (`notes/k8s-unified-scope.md`) | `k8s_safe_single_process` (`k8s_robust_single_process`; retired 2026-11-22 at the net swap, tag `single-process-final`, restored 2026-11-23 over the net extension, `notes/single-process-restore.md`) |

## `bbolt/`: bbolt (`go.etcd.io/bbolt`, the fork with its bodies; the part `Bbolt/`)

| dir | was | what it is | headline result |
|---|---|---|---|
| `bbolt/bank` | `bbolttest` | bbolt's top-level test: a bank whose transfers and snapshot reads must be durable and strictly serializable across crashes (porcupine) | (in progress) |
| `bbolt/netscw` | – | bbolt's self-checking workload over the network (project `bbolt-netscw`, main tree): a server of real bbolt (project `bbolt`) on a machine that crashes and restarts, a checker on one that never crashes running one-shot transactions and interactive sessions from goroutines it forks without end, each round's history checked by porcupine (strict serializability, durability of acknowledged commits) | `netscw_robust` (stated, not proved) |
| `bbolt/etcdapi` | – | bbolt's self-checking workload restricted to the API etcd's backend uses (project `bbolt-etcdapi`, main tree; etcd-grove#88): `netscw`'s deployment and checking over etcd's options, top-level buckets, etcd's ranges and `Hash`'s root walk, snapshots by `Tx.WriteTo`, a read transaction shared by goroutines, and etcd's blocking defragmentation | `bbolt_etcd_robust` (stated, not proved) |

## `lib/`: shared code

| dir | was | what it is |
|---|---|---|
| `lib/etcdstart` | `common` | starting etcd for the `etcd/` examples (a member, its gRPC service, a client) and the watch workload's checks |
| `lib/lintest` | `lintest` | the porcupine driver: concurrent clients, traced operations, a linearizability check (instances `counter`, `logkv*`) |
| `lib/durable` | `durable` | a node's durable state, files read and written whole (the Go side of `durableExt`) |

## `osfs/`: programs over the Linux file extension

| dir | was | what it is |
|---|---|---|
| `osfs/bboltfs` | `bboltfs` | minibolt, the file extension's acceptance test |
| `osfs/envagree` | `envagree` | the smallest program that needs `os.Environ` and `os.Getenv` to read one environment |
| `osfs/crashlog` | `crashlog` | the smallest crash-safe program: a commit flag guarding 8 bytes |
| `osfs/semantics` | – | not a program: one Go example per decision of the file extension's semantics, saying why (not translated) |

## `goose/`: proof techniques over goose's primitives

| dir | was | what it is | headline result |
|---|---|---|---|
| `goose/prophkv` | (new) | `GetAny` reads a map twice and returns one answer, chosen at random afterwards: a plain logically atomic spec over a prophecy patch (`etc/proph-patches/prophkv/`) | `goose_prophkv_safe` |

`axiomcx/` holds counterexamples to trust-boundary axioms (`notes/axiom-review/`), not examples.
`premisefix/` holds the Go tests of premise fixes 1 (2026-11-10): Go's behavior that a closed theorem's
premise or a trust-boundary axiom was restated to (`bootfg`: `bootstrap`'s feature gate; `confchange`:
`proto.Marshal` of a raft conf change); `etc/gates.sh` runs them.

The raft key-value stores repeat their harness (`check.go`, `cluster.go`, `kv.go`): each is a
separately verified package. Sharing it would be a package of its own with its spec (a follow-up
in `notes/examples-layout-plan.md`), not a copy.
