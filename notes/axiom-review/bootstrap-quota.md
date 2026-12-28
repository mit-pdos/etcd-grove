# `bootstrap`'s axioms at a database quota of the deployment's own (#102 item 16)

`bootCfgOk` (`InvBoot.lean`) is a premise of the four `bootstrap` axioms: `wp_proofOne`, `wp_proof_dist`, `wp_proofUnserved`
in their specs, `wp_proofRestart` through `bootstrapRestartContract` (`InvRestart.lean`). Its text is unchanged. Its quota
part, `storage.openMmapOk` (`InvOpen.lean`), always admitted `q <= 0`, `q = 2^31` or `q + q/10 <= 2^46`. The quota
workload's deployments are the first of etcd-dist to use the axioms at a quota other than 0: `WellFormed` gives
`0 <= q <= 8 GiB`, and `bootCfgOk_ofQ` the premise. No axiom claims anything new.

Sources: etcd at the pin `683d2a83b784`, `server/` below; bbolt at `8ca0aa7c0435`.

## (a) What Go does with `QuotaBackendBytes`

At the start, under `bootstrap`:
- `storage/backend.go:56-58` (`newBackend`): for `q > 0`, `q != 2 GiB`, `MmapSize = q + q/10`; else the default, 10 GiB
  (`storage/backend/backend.go:45,187`). This is the only use of the quota under `bootstrap`. It is reached from
  `OpenBackend` (`etcdserver/bootstrap.go:326`) and, at a restart with a newer snapshot, from `RecoverSnapshotBackend`
  (`bootstrap.go:557`, through `OpenSnapshotBackend`, `storage/backend.go:66-78`): the same function and configuration.
- `MmapSize` becomes bbolt's `InitialMmapSize` (`storage/backend/backend.go:228`), and nothing else.
- No log line under `bootstrap` has the quota (`bootstrap.go:390-393` log the database's size, for the defragmentation at
  start, which `bootCfgOk` keeps off).

After it, outside the axioms:
- a snapshot from the leader opens a backend through the same function (`etcdserver/server.go:1103`);
- a defragmentation opens its copy and reopens the database with the same options (`storage/backend/backend.go:524-537,603`);
- `NewBackendQuota` (`storage/quota.go:75-123`; from `apply/uber_applier.go:69`, `api/v3rpc/quota.go:93`) sets a gauge,
  logs once, and warns above 8 GiB, which `WellFormed` excludes;
- `maintenance.go:293` (`Status` reports it) and `server.go:2056` (a log line when a write is refused).

`embed` (`embed/etcd.go:205,318`, `embed/config.go:225,616`) copies and prints it; the deployments do not use `embed`.

## (b) The sizes

`q + q/10` in `int64`: no overflow and positive for every `0 < q <= 8 GiB`. bbolt maps
`mmapSize(max(file size, InitialMmapSize))` (`db.go:559-573`): the next power of two from 32 KiB to 1 GiB, above that the
next multiple of 1 GiB (`db.go:681-713`).

| quota | `q + q/10` | mapped |
|---|---|---|
| 256 KiB | 288358 | 512 KiB |
| 1 MiB | 1153433 | 2 MiB |
| 8 GiB | 9448928051 | 9 GiB |
| 0 (default) | 10 GiB | 10 GiB |

- Large end: `mapped` is at most 9 GiB, less than the 10 GiB of the default, which every other deployment maps.
- Small end: a small map is not a limit on the file. A database already larger than `q + q/10` is mapped at its file's size,
  and one that outgrows its map is remapped (`db.go:1420-1421`). A remap waits for the open read transactions
  (`mmaplock`), a delay and not a failure.

## (c) Evidence

- Run (2026-12-24): one member as a process of its own, a put, `SIGKILL`, a restart, the put read back, at each quota
  (`bootstrap-quota/open_test.go.txt`, run as a file of `examples/etcd/dist/client`). The map's size is
  `/proc/PID/maps`'s:

  | quota | mapped | file, first start | file, restart | disk used, restart |
  |---|---|---|---|---|
  | 256 KiB | 524288 | 524288 | 524288 | 524288 |
  | 1 MiB | 2097152 | 2097152 | 2097152 | 2097152 |
  | 8 GiB | 9663676416 | 16801792 | 16801792 | 16801792 |

  The mapped sizes are the table's above; at 8 GiB the file stays at 16 MiB.
- Fault rounds of the quota workload at 256 KiB and 1 MiB, whose members restart (the coordinator's runs of `TestDist`, not
  repeated here): 25 earlier ones, and on the approved Go text (2026-12-24, all rounds checked) 12 with the race detector
  (380 kills, 201 partitions, 106 link faults) and 8 with power losses (105 power losses, 118 kills).
- Not run: a database filled near 8 GiB, and a snapshot from the leader at 8 GiB. Both by reading only.
