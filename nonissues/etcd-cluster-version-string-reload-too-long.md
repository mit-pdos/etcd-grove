---
upstream: none
checked: 2026-12-04
links: []
blocks-proof: no
---
# membership: a cluster version whose normalized form exceeds 256 bytes is saved, then panics every restart

`SetVersion` saves `ver.String()` to the backend. On restart, `ClusterVersionFromBackend` reads it back
with `semver.MustParse`. Masterminds/semver's `String()` can be up to 4 bytes longer than the string it
was parsed from: it drops a `v` but adds a missing `.0` minor and patch. So a valid 256-byte version such
as `"v1-" + 253×"a"` (below the server's version, so `SetVersion` accepts it) is saved as a 259-byte string.
That string `NewVersion` refuses (`ErrVersionTooLong`), and every later `Recover` panics.

**Why not an issue:** a precondition etcd meets. Only the leader's version monitor proposes
`ClusterVersionSet`, always as `Major.Minor.0` (at most 43 bytes), and authenticated peers are trusted
input. The behavior is shown with etcd's real functions (`MustParse`, `MustDetectDowngrade`,
`MustSaveClusterVersionToBackend` on a bbolt backend, `ClusterVersionFromBackend`) by
`TestAtMostServerChain` in `examples/axiomcx/semverparse`, not through a client.

## Proof

no: the restated `apply.semverAtMostServer` (`notes/axiom-review/semver-parse.md`, applied 2026-12-04,
approved by coordinator-E on #50, 7399957543; ledger entry in `notes/specs-only/ledger.md`) requires the
rendering to be at most 256 bytes. It is a premise the monitor meets. The opaque text before it did not
exclude the case, so `clusterImageOk_restModel` with `Recover` was false at the statement level, though no
program reaches it.
