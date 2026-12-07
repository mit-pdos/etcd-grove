---
upstream: none
checked: 2026-12-07
links:
blocks-proof: no
---

# bbolt (fork): `needsInit` keeps an `init` whose meta page headers are torn, which `Tx.Check` then reports as corrupt

The fork's crash-safe `init` (`issues/bbolt-init-not-crash-safe.md`; pin `8ca0aa7`) writes and syncs pages 2 and 3,
then the two meta pages. On reopening, `needsInit` (`db.go:823-866`) keeps the file when both meta structs validate
over their pages. A crash during the meta write that tears inside one 512-byte sector can keep both meta structs whole
but leave a zero byte in a meta page's header (its id or flags). `Open` accepts the file: the empty database at txid 1,
with correct data. But `Tx.Check` reads `tx.page(0)`/`tx.page(1)` (`tx_check.go:60-61`), whose `FastCheck`
(`internal/common/page.go:90-96`) asserts on the zero flag or id, and `check` recovers that and reports the database
as corrupt (`tx_check.go:39-44`). `Tx.Page` reports the page's type as `unknown<00>` (`tx.go:679`). This lasts until
the commits of txids 2 and 3 have rewritten both meta pages.

**Why not an issue:** found by code reading (the fresh review of `bootstrap.wp_proof_dist` at `dbLeft`'s init arm,
`notes/axiom-review/hf0e-dbleft-init.md`, caveat 3). No panic and no wrong data. It needs a torn write inside one
sector, which real disks do not normally produce, though the per-byte crash model (`fileInitC`) admits it. The etcd
server never calls `Check` (only `etcdutl snapshot status` does), and the condition heals after two commits. No test.

## Proof

no: `Open` gives the empty database either way; neither `dbLeft` nor `bootstrap.wp_proof_dist` depends on the headers.

## Notes

A fix would be for `needsInit` (or `Open`) to also require the meta pages' headers to be `init`'s, re-initializing
otherwise, as it does for a meta that does not validate.
