---
upstream: none
checked: 2026-12-28
links: []
blocks-proof: no
---

# etcdserver: a member restarted in the same process can install another snapshot's partial file as `<id>.snap.db`

A server's stop does not wait for a snapshot it is still receiving. If the member is started again in the same
process while the old receive is running, the new start removes the old receive's temporary file, and a later receive
may take the same temporary name. The old receive then puts the new, partly written file in place under its own
snapshot's name and reports success.

**Why not an issue:** no test forces it. The temporary name is a random 32-bit number (`os.CreateTemp`), so two saves
share one with probability about 1 in 2^32. Found by reading the code at the fork's pin
`upamanyus/etcd@49160b19be84`, and checked by reading at etcd `main` `f85a0b355cd1`; never reproduced.

**How:**
1. The old handler (`rafthttp/http.go`, `snapshotHandler.ServeHTTP`) is in `SaveDBFrom` (`snap/db.go:39`): it has
   written, synced and closed `tmpX`, and not linked it yet (`db.go:62`; `os.Rename` upstream). The link is by name.
2. The member stops. `EtcdServer.Stop` stops the transport's peers, not its HTTP handlers. `embed.Etcd.Close` calls
   the peer listener's `http.Server.Shutdown` with a one-second timeout and ignores its error
   (`server/embed/etcd.go:473-480`), so a longer receive goes on after `Close` returns.
3. The member starts again on the same directory: `bootstrapSnapshot` removes every `tmp*` (`bootstrap.go:251`).
4. A new receive's `CreateTemp` picks `tmpX` again and has written part of its data.
5. The old handler links `tmpX` as `<id>.snap.db`, syncs the directory and returns success.

Without the reuse in step 4 nothing goes wrong: the old link fails, and the save returns an error. A process that
exits has no old handlers, so the etcd binary is not affected; a program that embeds etcd and restarts it is.

## Proof

It made the trusted specs of `Snapshotter.SaveDBFrom` ("the saved file is the complete database") and of `bootstrap`
at a restart (the removal of `tmp*`) jointly false for `examples/etcd/restartN`, which restarts a member without
waiting for the old handlers. `examples/etcd/restart` (`raftSwap.close`) waits, so it was not affected.

Fixed in the fork (https://github.com/upamanyus/etcd/pull/2, `3794a1f1f2c6`): `Transport.Stop` refuses new snapshot
receives, ends the running ones' reads and waits for them. Its test, `TestTransportStopEndsSnapshotReceive`, shows the late
write after `Stop` without the fix, not the partial file. A save now borrows a share of the snapshot directory's marker
(`snapDirShare`) and gives it back at its return, and a restart's clean needs every share, so `bootstrap` at a graceful
restart is proved (`wp_bootstrapRestartGraceful`) and the axiom `bootstrap.wp_proofRestart` is gone.
