---
upstream: none
checked: 2026-12-03
links: []
blocks-proof: yes
---

# bbolt: a read transaction can see a commit that a power loss then undoes

`Tx.Commit` writes the new meta page, releases `metalock`, and only then `fdatasync`s it
(`writeMeta`, `tx.go:612-625` at the goosed fork's pin `ea4cab5`; the same order in v1.5.0). A read
transaction begun in that window (`beginTx` takes `metalock` and picks the higher valid meta through
the mapping, `db.go:886`, `meta()` `:1230-1246`) reads the new commit's data. If the power fails
before the `fdatasync` completes, the file comes back at the previous meta page: the reader's answer,
already given to its client, showed data the database no longer holds, although the writer's
`Commit` never returned.

**Why not an issue:** no test, found by code reading (planning `netscw_robust`,
`notes/bbolt-netscw-proof-plan.md`, finding F1); bbolt documents durability only for a `Commit`
that returned, and nothing about what a reader may see, so this is behavior bbolt does not
guarantee rather than a bug. etcd is not affected: its backend begins its shared read transaction
only after its own commit returned (`batchTxBuffered.unsafeCommit`,
`server/storage/backend/batch_tx.go:400-405`), and its durability rests on the WAL.

## Proof

yes: `examples/bbolt/netscw`'s checker requires every answered read-only transaction to be
linearizable with every later audit, which this execution violates (a known View saw the unacked
commit `W`, the post-crash audit does not see it, and `W` is the only writer of that value), so
`netscw_robust` is false of the model as stated; the plan proposes that the server make a read-only
transaction's view durable (`db.Sync()`, or a `Begin(true)`/`Rollback` barrier) before answering it.
bbolt's frozen specs already allow it: `Tx.Commit.spec` fires the client's update at the meta write,
and `boltCrashRec` lets a crash come back at the previous data (`Dl`) until the commit is synced.

## Notes

Reachable only with a power loss (or kernel crash) while the server runs: after a process kill the
page cache keeps the meta page. The SpecPlan's bbolt already separates the two points
(`commitAU` fired at the meta write and at the sync, `DB.Sync`; `notes/bbolt-specplan-convergence.md`,
S5).
