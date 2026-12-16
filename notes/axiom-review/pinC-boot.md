# pinC boot: the bootstrap axioms' translate-closure rows (etcd-grove#94, 2026-12-16)

The 72 `closure` rows of `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist` (18 KEYs x 4
axioms; `/shared/tmp/ps2/pinC/closure-vias.txt`). No axiom's binders changed: every KEY's package is in the import closure
of `etcdserver`'s `Assumptions` (the axioms' `package_sem`) once its entry is pinned, `internal/godebug` and `net/netip`
through `net/url`'s new imports. No spec changed; no axiom added.

| KEY (via) | outcome | Go | new frontier |
|---|---|---|---|
| `types.NewURLsMap` (`bootstrapNewClusterNoWAL`) | translated, with `parse` | `client/pkg/types/urlsmap.go:29`, `:88` | `strings.IndexAny`/`Index` (Perennial, translated), `NewURLs` (trusted opaque) |
| `v3discovery.JoinCluster` (`bootstrapNewClusterNoWAL`) | trusted opaque | `server/etcdserver/api/v3discovery/discovery.go:130` | -- (`clientv3` network client) |
| `etcdserver.bootstrapExistingClusterNoWAL` (`bootstrapCluster`) | trusted opaque | `server/etcdserver/bootstrap.go:343` | -- (HTTP join; `VerifyJoinExisting`, `ValidateClusterAndAssignIDs`, `GetClusterFromRemotePeers`, `isCompatibleWithCluster` names only) |
| `bootstrappedWAL.CommitedEntries` (`bootstrapWALFromSnapshot`) | translated | `bootstrap.go:755` | raftpb getters, zap `Logger.Info`/`Uint64`/`Int` |
| `bootstrappedWAL.AppendAndCommitEntries` (same) | translated | `bootstrap.go:780` | `wal.WAL.Save` (translated), zap `Logger.Fatal`/`Error` |
| `bootstrappedWAL.NewConfigChangeEntries` (same) | trusted opaque | `bootstrap.go:770` | -- (`serverstorage.CreateConfigChangeEnts`/`GetEffectiveNodeIDsFromWALEntries`, `server/storage/util.go:34`, `:101`, names only) |
| `walpb.Snapshot.String` (`walpb.ValidateSnapshotForWrite`) | trusted opaque | `server/storage/wal/walpb/record.pb.go:104` | -- (protobuf reflection) |
| `netutil.resolveTCPAddrs` (`netutil.urlsEqual`) | translated | `pkg/netutil/netutil.go:66` | `url.Parse`/`URL.String` (translated), `fmt.Errorf`, `resolveURL` (new trusted opaque, `netutil.go:91`: reads the `[[skip]]`ped `resolveTCPAddr`, DNS) |
| `unix.Mlock`, `unix.Munlock` (`bbolt.mlock`/`munlock`) | trusted opaques | x/sys v0.48.0 `unix/zsyscall_linux.go:1926`, `:1968` | -- (system calls) |
| `godebug.Setting.Value`, `IncNonDefault` (`url.parseHost`) | trusted opaques; `net/url` imports `internal/godebug` | go1.27.3 `internal/godebug/godebug.go:157`, `:121` | -- ; godebug's `init` (`godebug.go:217`) a trusted no-op model |
| `netip.ParseAddr`, `netip.Addr.Is4` (`url.parseHost`) | trusted opaques; `net/url` imports `net/netip` | go1.27.3 `net/netip/netip.go:114`, `:460` | -- ; `z4`, `z6noz` (`netip.go:69-70`) `[[skip]]` |
| `os.setStickyBit` (`os.Mkdir`) | trusted opaque | go1.27.3 `os/file.go:351` (never called on Linux: `file.go:338`, `sticky_notbsd.go:9`) | -- (`Chmod` names only) |
| `os.Getwd` (`filepath.unixAbs`) | trusted opaque | go1.27.3 `os/getwd.go:26` | -- (`getcwd`, `stat`) |
| `filepathlite.replaceStringByte` (`filepathlite.FromSlash`) | translated | go1.27.3 `internal/filepathlite/path.go:191` | `stringslite.IndexByte` (Perennial, translated) |
| `poll.FD.SetBlocking` (`os.File.fd`) | trusted opaque | go1.27.3 `internal/poll/fd_unix.go:121` | -- (`fcntl`) |

None of the new opaques has an axiom of its own: "nothing is claimed about it" (the closure walk stops at it).

## `net/url` imports `internal/godebug` and `net/netip`

The four names `parseHost` calls live in packages `net/url` did not import (so that their initializers did not run,
#81 D5). The only class that can pin them for the bootstrap axioms (whose top-level callers take only their main
package's `Assumptions`) is one in `net/url`'s import closure, so `net/url` now imports both (as Go's does). What
importing them runs: `internal/godebug`'s `init` (trusted, a model that does nothing: its two runtime hooks act only on
what the opaque `Setting` methods and `runtime/metrics` read) and nothing of `net/netip` (its two `unique.Make`
sentinels `[[skip]]`ped). `etc/gen-init.py` generates the two packages' `Init.lean` (no axiom); their `PkgInit.lean`
(fact `True`) are new; every `PkgTable` reaching `net/url` gains the two packages.

## Trusted changes (verbatim: the goose configuration lines; the docstrings are in the `TrustedCode` files named)

See the commit's diff of `Code/**/*.toml` and `TrustedCode/**`; listed in the helper's report.
