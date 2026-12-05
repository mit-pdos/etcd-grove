/- Lean-first (no Rocq counterpart).

`(*store).hashByRev(rev)`: an interim trust-boundary axiom (#85 S6, option (B), coordinator-E #85 7431609045),
in place of the `/members/hashkv` route axiom: with it the proved route (`EtcdServer.HashKVHandler.wp_proof`,
`hashKVHandler.ServeHTTP.wp_proof`, `hashStorage.HashByRev.wp_proof`) can be linked.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__hashByRev

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- **`s.hashByRev(rev)` on a store, at any revision** (interim trust boundary, #85 S6 (B); reviewed:
`notes/axiom-review/peer-routes-s6.md`, T3, survives; approved #85 7431609045).

*What it asserts of the Go code* (etcd fork `upamanyus/etcd` at `d60ae05`, `.lake/go-src/etcd`,
`server/storage/mvcc/`): `s.hashByRev(rev)` (`kvstore.go:167-195`), on a store `s` (`isStore s γ`) with the store's
reader lent (`storeReaderC s γ`: slots of `s.mu` and `s.revMu` and a ticket of the readers' pool, whose slot holds a
reader's token of the backend), at any `int64` `rev`, returns (no panic, no stuck thread, no goroutine left), gives
the reader back, and its error is `nil`, `ErrCompacted` or `ErrFutureRev` (`hashErrOk`). The hash and revision
returned are not stated.

*Why it is true.* Go: under `s.mu.RLock()` and `s.revMu.RLock()` it reads `compactMainRev` and `currentRev`
(lines 171-174); a positive `rev` below the first is `ErrCompacted`, above the second `ErrFutureRev` (176-182), so
the `rev + 1` of `kvHasher.WriteKeyValue` (`hash.go:63`) cannot overflow (`rev ≤ currentRev`, at most `2^63 - 5`,
the revision budget; `rev = 0` means `currentRev`). `s.kvindex.Keep(rev)` (186; `index.go:230-239`) does not
panic at any `rev`, negative and `MinInt64` included (`keyIndex.keep` indexes a generation's last revision only
when it is not empty; measured at `-5` and `MinInt64`). The walk `unsafeHashByRev` (`hash.go:34-41`) runs
`UnsafeForEach` over the whole `Key` bucket, and `WriteKeyValue` decodes every key with `BytesToRev`, which panics
on a key not 17 or 18 bytes long, without the `_` separator or with a negative revision (`revision.go:98-110`).
No key of a store this spec applies to is such a key: `isStore` comes only from `NewStore`, whose pre
`restoreImageM`/`imageOk` (`Api/SnapImage.lean`, through `keyView`, `InvStore.lean`) fixes the store's view to the
whole `Key` bucket, `revBytes` of the log's revisions (both below `2^63`); later writes go through a put session's
`Unlock`, which must rebuild the store's resource from the log, so add no other key; compaction only deletes (the
bucket is thin of the view, `thinV`). The walk's `tx.RLock()` is taken under `s.mu.RLock()` (189, before 191's
`RUnlock`), so before any `Restore`; the backend's close (`Close` → `batchTxBuffered.commit`, `batch_tx.go:330`)
and defrag (`backend.go:652,762`) take `readTx.Lock()`, which waits for the walker's `RUnlock`, so the walk sees an
open backend. `UnsafeForEach`'s error is only the visitor's, which is `nil`. The review found no counterexample
(attacks A1, A3, A4, A5) and `examples/axiomcx/peerroutes` exercises the route under load, defrags included.

*What it replaces.* The route axiom `EtcdServer.HashKVHandler.wp_proofRaft` (the route at the raft network's
protocol, deleted), which this implies through the proved route: the same Go fact one function lower, a smaller
trust base.

*What retires it.* A spec of the read transaction's walk of the `Key` bucket (`keyForEach`, `HashByRevDefs.lean`:
`UnsafeForEach` yields only the keys of the store's view, which `unsafeHashByRev.wp_proof` already takes), with the
walker's backend reader accounted across `Restore` (it is given back after `RUnlock`, `retiredAt`), and `Keep`'s
spec at negative revisions; then `store.hashByRev`'s proof. -/
axiom mvcc.store.hashByRev.wp_proof : mvcc.store.hashByRev.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial

end
