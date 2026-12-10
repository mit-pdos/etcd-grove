# Changes to go-craq in this verified copy

This directory is go-craq (github.com/despreston/go-craq at ab75566) with the changes below. They
were made so that Grove's self-checking workload theorem could be proved about it
(https://arxiv.org/abs/2612.15270, Section 5). AI agents found these issues during the proof and
proposed the fixes. We reviewed them, but we have not fully validated that every one is a genuine
bug in practice. "Test can trigger" says whether some run of our workload test can trigger the
issue. The test runs clients against a real deployment (a coordinator, a chain of 3-5 nodes over
`net/rpc`, the in-memory `store/kv`, nodes joining late and being removed) under the network
faults the theorem allows. The full change is `diff -ru` of this directory against upstream ab75566. Changes
made only for verification (no behavior change) and for our deployment (`cmd/` and the other
stores are not used; `examples/` is our test adapter) are not listed.

| ID | Problem in the released code | Fix | Test can trigger |
|---|---|---|---|
| R4 | `Update` replaces a node's neighbors and `IsTail` under `n.mu`, but `Write`, `ClientWrite`, `Read` and the commit path read them unlocked. The result is a data race, and after a reconfiguration a nil neighbor panics (`Node.Write`, `sendCommitToPrev`, `resetNeighbor`). | Read the neighbors and `IsTail` under `n.mu` (released before the RPC to the next node), and return an error on a missing neighbor. (`node/node.go`) | Yes |
| C1 | `Node.commit` writes `n.latest` without a lock while other RPC handlers read and write it: "fatal error: concurrent map writes" at a node, also fault-free. | Every caller of `commit` holds `n.mu`; `LatestVersion` and `backfillLatest` lock too. (`node/node.go`) | Yes |
| R6 | A node the coordinator removed while it was alive is never told. It keeps answering `Read` from its own committed data, so a read can return an old value after a newer write returned. The same holds for a removed tail that still answers `LatestVersion`, and for a node that has not joined or caught up yet. | Only the coordinator moves the tail role, and the old tail is told it is no longer the tail first. `Read` at a non-tail node always asks the tail for the latest version, and `LatestVersion` answers only at the tail. (`node/node.go`, `coordinator/coordinator.go`) | Yes |
| F1 | `Node.Start` calls `log.Fatalf` when the node's announcement to the coordinator fails (any dial or call failure), so the node process exits. | Log the failure and return the error. (`node/node.go`) | Yes |
| W1 | The head computes a write's version from its store. While an earlier write of the same key is still dirty it gets version 0, so two concurrent writes of a key can get the same version with different values. A new head also reuses versions the old head assigned. | The coordinator assigns versions from one counter under its lock and calls the head's `Write`. (`coordinator/coordinator.go`) | Yes |
| R7 | Removing the chain's only node leaves an empty chain. The next node to join starts empty and answers "key doesn't exist" for keys whose writes had returned. | `RemoveNode` refuses to remove the last node. (`coordinator/coordinator.go`) | Yes |
| R5 | `Coordinator.Write` and the ping loop read `cdr.replicas` unlocked while `RemoveNode` and `AddNode` change it (data race). | `Write` reads it under `cdr.mu`, and the ping loop iterates over a copy taken under `cdr.mu`. (`coordinator/coordinator.go`) | Yes (data race) |
| J1 | `Coordinator.AddNode` changes `replicas` and `tail` without the coordinator's lock (data race with `Write`, `RemoveNode` and the pings). | Hold `cdr.mu` throughout `AddNode`. (`coordinator/coordinator.go`) | Yes (data race) |
| C2 | `updateAll`'s goroutines call `node.Address()`, which has a value receiver and so copies the whole struct, while other code writes its fields (data race). | Use a pointer receiver. (`coordinator/node.go`) | Yes (data race) |
| J2/J3 | `AddNode` tells the other nodes about the new tail in goroutines and returns before they know, so the old tail keeps committing writes without forwarding them. The new node also sets itself up after `AddNode` returns, outside any lock: nodes can route reads to it before it has caught up, and applying the reply late can undo a newer `Update`. | Under the coordinator's lock, the old tail is told it is no longer the tail first. The new node is then set up with `Update`, which catches up with its predecessor before the node acts as the tail. The other nodes are updated synchronously, and only then does `AddNode` reply. The node no longer applies the reply. (`coordinator/coordinator.go`, `node/node.go`) | Unclear |
| R3 | When the tail is removed, the coordinator updates all nodes in parallel. The new tail can commit a write while the head still asks the removed tail for the latest version, so a read says "not found" after the write returned. | Fence the old tail, update the new tail first (it catches up through `BackPropagate`), then update the others. (`coordinator/coordinator.go`, `node/node.go`) | Unclear |
| R8 | An `Update` whose RPC failed may still run at the node later. Applied after newer `Update`s, it installs an old position, for example a second tail. | After a failed `Update`, the coordinator sends that node no more metadata (`sendMeta`). (`coordinator/coordinator.go`) | Unclear |
| R1 | `kv.Commit` of a version the store does not hold drops the key's oldest item. With one item the slice becomes empty, and the next `AllNewerCommitted`/`AllNewerDirty` panics on index `[-1]`. This can happen after a removal. | Return `ErrNotFound` and leave the items unchanged. (`store/kv/kv.go`) | Unclear |
| R2 | `kv.Commit` removes "older" items by slice position. When versions arrive out of order, for example a stale `BackPropagate` reply applied after a newer write committed, it deletes a newer committed write. | Keep the items whose version is at least the committed one. (`store/kv/kv.go`) | Unclear |
| kv-ANC | `kv.AllNewerCommitted` looks only at the key's last item. If that item is dirty, or older than another item, the newest committed version is never propagated. | Take the key's committed item with the highest version. (`store/kv/kv.go`) | Unclear |
| latest | `n.latest[key]` is set to whatever version is committed last. Commits can arrive out of order, so it can go backwards. | Keep the maximum. (`node/node.go`) | Unclear |
| B1 | `backfillLatest` takes the last committed version `AllCommitted` returns for a key, not the newest. | Keep the maximum, under `n.mu`. (`node/node.go`) | No (the in-memory store is empty at start) |
| N1 | `NodeClient.LatestVersion` calls `"RPC.Commit"` with a string argument. The server rejects it, so every read of a dirty key at a non-tail node fails. | Call `"RPC.LatestVersion"`. (`transport/netrpc/node.go`) | No (reads fail, never wrong) |
| N2 | `NodeBinding.FwdPropagate`/`BackPropagate` dereference a nil response when the store returns an error (panic). | Check the error first. (`transport/netrpc/node.go`) | No (`store/kv` never fails these) |
| E1a | `net/rpc` sends an error as its `Error()` string, and the client treats an empty string as success. `Coordinator.Write`/`AddNode` pass lower-layer errors through unchanged, so a failed write with an empty message would look successful. | Wrap the errors with a non-empty message. (`coordinator/coordinator.go`) | No (real errors are never empty) |
| E1b | The same in the node: `Node.Write`, `Update`, `sendCommitToPrev` and `Read` pass errors through. | Same as E1a. (`node/node.go`) | No (real errors are never empty) |

21 fixes, of which 9 the test can trigger, 7 unclear (5 cannot be triggered by the test).

## Seeing the full diff

```
git clone -q https://github.com/despreston/go-craq upstream && git -C upstream checkout -q ab75566
git clone -q --depth 1 --filter=blob:none --sparse https://github.com/mit-pdos/etcd-grove
git -C etcd-grove sparse-checkout set examples/dsverify/craq
diff -ru -x .git -x examples -x 'go.*' upstream etcd-grove/examples/dsverify/craq
```

`examples/` is our test program; files only in `upstream` are ones this copy does not use, and new
`*_test.go` files are the fixes' tests.
