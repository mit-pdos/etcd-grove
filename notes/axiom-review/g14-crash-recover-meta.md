# G14: `bootstrapCrashContract`'s second case without the old backend's term key (`Proof/go_etcd_io/etcd/server/v3/etcdserver/InvCrashImage.lean`)

2026-12-03. Found by the bootstrap restart S5 session (eleventh session, branch `s5-bootstrap/2026-12-02`,
`notes/bootstrap-restart-s5.md`, Packet (S5), "G14") while proving the restart core's second case; fix decided by
coordinator-E and agreed by etcd-grove-03 (#50 7370252236, 7370266248); applied in the twelfth session. The class of
AR-11 ([ar-11-crash-bootlen](ar-11-crash-bootlen.md)): a statement false of Go, made true. Earlier reviews of the
same case: [c-i2-snapdb](c-i2-snapdb.md) (2026-11-25).

## What was false

`bootstrapCrashContract.recover` (the second case of `bootstrapCrashContract`, the `.snap.db` recovery, `i < σ.b =
j`) took, of the old backend's data `D` (the file at the backend's path), only its consistent index:
`backend.dget D meta consistent_index = encMeta i`. It promised a safe run (`err ≠ nil`, or `bootOkR` at the snapshot
file's `(j, Ls, Ds)`) for every such `D`.

## The Go path

`bootstrap` → `bootstrapBackend(cfg, haveWAL = true)` (the etcd pin `d60ae0595`, `server/etcdserver/bootstrap.go`):
`OpenBackend` opens the **old** backend with the consistent index's hooks, then "restore consistentIndex" reads the
stored pair (`ci.ConsistentIndex()` → `schema.ReadConsistentIndex` → `UnsafeReadConsistentIndex`), and only then
`recoverSnapshot` finds the stored index below the WAL snapshot's and opens `<j>.snap.db` in its place.
`schema.UnsafeReadConsistentIndex` (`server/storage/schema/cindex.go:39-51`) reads the `term` key and calls
`binary.BigEndian.Uint64` on its value, which panics on a value shorter than 8 bytes. So a `D` at `i ≠ 0` whose `term`
value is short met the case's premise and made `bootstrap` panic. (Also: the open's hooks keep the stored pair as the
batch lock's resource, `metaTMR cl`, which needs the pair committed or the index `0`: `bootstrapBackend.spec` takes
`metaIs D m0` and `⌜m0.1 = 0⌝ ∨ srvCIPair cl m0.1 m0.2` for the data it opens, whatever the branch.)

## The fix

The second case's pure premise has `metaIs D (i, metaTermOf D)` (the `consistent_index` and `term` keys well formed,
the term the stored one; it implies the old conjunct) in place of the consistent index alone, and the case takes the
wand premise `(⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) -∗`, as the first case does at its `D`. Reachable images
carry both: the crash image (`srvCrashImageAt`) has `imageRestAt … i … D` (so `metaIs`, `imageRestAt_metaIs`) and its
pair row.

## Trust impact

None. `bootstrapCrashContract.law` (`CrashInterim.lean`) is an `abbrev` with no users (not an axiom, no `sorry`, in no
`etc/tcb-baseline.txt` or collection line), and the contract was otherwise only `NewServer.specC`'s premise `#HbootC`
(`NewServer.wp_proofC`, unlinked); no proved or exported result rested on the false case. Since the same day the
contract is proved from the restart core (`bootstrapCrashContract_of_core`, the server Link's
`wp_bootstrapCrashContract`), over `bootstrapBackend.tornObl` and the Link's pending entries.
