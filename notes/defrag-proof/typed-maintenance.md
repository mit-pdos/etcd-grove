# Maintenance in the deployed client list (#98)

## Scope

The [direct clients](direct-clients.md) call the generated workload functions.
The deployed list also runs validation, dispatch, synchronization and remote
nodes. A Maintenance workload has one orchestrator and no remote nodes.
Go permits at most one workload of each kind. That orchestrator can still
run many concurrent loops. Authentication workloads run alone.

## Boot and registration

`Deployment.authOff_of_maint` derives the authentication setting from
validation. A deployment containing Maintenance takes the full service
registration on fresh boot and restart. The other branch uses the original
registration. Both branches use `etcdBootC_of_shares` for the same machines,
in the same order. Invalid inputs still reach the validation proof.

`etcdSvcMaintW_preserves` proves equality of every previously defined entry.
The extra methods are Defragment, HashKV and Alarm. `etcdSvcMaintW_authOn`
proves equality of the entire tables when authentication is on.
`maintAddrAt_calls` gets the KV and Watch contracts and the Maintenance
service from one address registration. `maintClientsAt_lease` pairs that
member's address with its own lessor slot before hiding the member ID.
Hash agreement is instantiated with each invoking machine's local names.

## Watch review

The old `membersAt` demands an exact table even for a caller that uses
one method. The full table and the old table differ on Maintenance names.
One cannot use a second registration to meet that demand. A registration
fixes the protocol at the address across restarts.

The [approved caller precondition](https://github.com/mit-pdos/etcd-grove/issues/98#issuecomment-7895766920)
uses `callerAddrAt` at each endpoint of `membersAt`. The witness
for each endpoint includes the actual service table and slot context.
For each method defined by the original table the new lookup must return
the very same entry, including its refusal flag. An authenticated caller
additionally requires whole-table equality. Server obligations stay exact.

The Watch, RequestProgress and authenticated Watch contracts are now
theorems. In `WatchTable.lean`, `tbl_watch_stream` opens the caller's
address registration once. It takes the Watch entry from the actual
service table by the lookup equality for the appropriate authentication
mode. Progress uses the existing stream. In `WatchOnTable.lean`, the
authenticated endpoint's exact registration supplies the caller view
through `callerAddrAt_of_addr`.

The prior
[Watch review, section 3](../axiom-review/p2-watch-c.md#3-the-none-entries)
explains why an unspecified method never guaranteed that its Go handler
was absent. The extension gives no authority to call a new method through
an old entry.

The proof of `etcdBootC_maint` applies `etcd_start_stable` directly to
the shares from this registration. The final `etcd_safe` theorem keeps
its original type. The deployment type now includes the new workload.
The proof of `etcd_safe_nocrash` reuses `etcd_safe` by showing that
an all-stable run has no possible crash step. The standalone direct
theorems still cover multiple Maintenance clients.

## Exercising the deployed code

From `examples/` with the pinned Go toolchain, run

```sh
go test ./etcd/dist -run '^(TestWellFormed|TestMainBootOnly)$'
DIST_RUN=1 DIST_WANT=maint DIST_OPS=75 go test -count=1 -short -v ./etcd/dist -run '^TestDist$'
```

The first command checks all legal pairings and the Watch plus Maintenance
startup path. The second requests a random mix containing Maintenance.
Inspect the workload list, number of crashes, defrags, hash comparisons
and alarm reads. A checked round can have zero successful comparisons.
The safety statement does not guarantee that an operation will finish.

## Crashes during defragmentation

Run this test on the deployment with the corruption checks and per-member
defrag setting wired into server startup. From `examples/` run

```sh
DIST_RUN=1 go test -count=1 -v -timeout=2h ./etcd/dist -run '^TestDefragCrash$'
```

The first deployment runs KV with Maintenance. The second runs Compact,
PutGet and Durable with Maintenance. Both enable the initial corruption
check and draw positive periods for both background checks. The test sets
opposite defrag modes on the first two members. It watches the snapshot
directory and requests a crash on creation, write, close, rename and
reopen. By default it targets each event three times per deployment.
The crash follows observation of the event, so the member may already
have executed more instructions. Each log entry reports the member's
configured mode and whether the harness simulated power loss. The test
requires every event in each deployment. It samples members randomly,
so inspect the logs for coverage of each mode at each event.

`robust.Run.CrashThen` uses the existing group lock and crash/restart
path. The callback records files left behind while the member is down.
Ordinary crashes pass a nil callback. This is test harness code outside
the translated member and client programs.
