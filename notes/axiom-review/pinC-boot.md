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

New `TrustedCode` declarations (docstrings in place): `go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery.lean` (new: `JoinCluster.impl`), `go_etcd_io/etcd/server/v3/etcdserver.lean` (`bootstrapExistingClusterNoWAL.impl`, `bootstrappedWAL.NewConfigChangeEntries.impl`), `go_etcd_io/etcd/server/v3/storage/wal/walpb.lean` (`Snapshot.String.impl`; copied to `RaftNoAx/` by `etc/copy-part.py`), `go_etcd_io/etcd/pkg/v3/netutil.lean` (`resolveURL.impl`), `golang_org/x/sys/unix.lean` (`Mlock.impl`, `Munlock.impl`), `internal/godebug.lean` (new: `Setting.Value.impl`, `Setting.IncNonDefault.impl` opaque; `init.«0».impl` a no-op model), `net/netip.lean` (new: `ParseAddr.impl`, `Addr.Is4.impl`), `os.lean` (`setStickyBit.impl`, `Getwd.impl`), `internal/poll.lean` (`FD.SetBlocking.impl`). New `[[skip]]`: `net/netip` `z4`, `z6noz`. Import added: `net/url` -> `internal/godebug`, `net/netip`.

The goose configuration lines (diff):

```
-  "IDSlice.Less", "IDSlice.Swap", "IDFromString", "URLs.Less", "URLs.Swap", "URLs.Sort"]
+  "IDSlice.Less", "IDSlice.Swap", "IDFromString", "URLs.Less", "URLs.Swap", "URLs.Sort",
+  # (etcd-grove#94 pinC boot, 2026-12-16) `NewURLsMap` (`bootstrapNewClusterNoWAL`'s, on the discovery
+  # branch) and the parser it calls, `parse` (urlsmap.go:29, :88), over `strings.IndexAny`/`Index`
+  # (Perennial's, translated) and the trusted `NewURLs`: until then names-only, a translate-closure row
+  "NewURLsMap", "parse"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `resolveTCPAddrs` (netutil.go:66, what `urlsEqual` calls on unequal
+# URLs: each URL re-parsed with `url.Parse`, its host replaced by `resolveURL`'s answer), with its body; until
+# then names-only, a translate-closure row. `resolveURL` (netutil.go:91: `net.SplitHostPort`, then the package
+# variable `resolveTCPAddr`, `[[skip]]`ped below, i.e. `net.Resolver.LookupIPAddr`, DNS) is trusted below.
-  "urlsToStrings"]
+  "urlsToStrings", "resolveTCPAddrs"]
-trusted = ["normalizeHost"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `resolveURL` trusted the same way, with no axiom of its own: nothing is
+# claimed about it (no proof passes `urlsEqual`'s unequal-URL branch); its body reads the `[[skip]]`ped
+# `resolveTCPAddr` (a DNS lookup), so it cannot be translated.
+trusted = ["normalizeHost", "resolveURL"]
-`resolveTCPAddr` (`= resolveTCPAddrDefault`, a function value) is read only by `resolveURL`, and the
+`resolveTCPAddr` (`= resolveTCPAddrDefault`, a function value) is read only by `resolveURL` (trusted), and the
+  # (etcd-grove#94 pinC boot, 2026-12-16) what `bootstrapWALFromSnapshot` calls under `--force-new-cluster`
+  # (bootstrap.go:755, :780): the committed prefix of the WAL's entries and their append with a `WAL.Save`; until
+  # then names-only, translate-closure rows (`NewConfigChangeEntries`, the third, is trusted below)
+  "bootstrappedWAL.CommitedEntries", "bootstrappedWAL.AppendAndCommitEntries",
+# (etcd-grove#94 pinC boot, 2026-12-16) `bootstrapExistingClusterNoWAL` (bootstrap.go:343, `bootstrapCluster`'s
+# branch for a member joining an existing cluster) and `bootstrappedWAL.NewConfigChangeEntries` (bootstrap.go:770,
+# `bootstrapWALFromSnapshot`'s under `--force-new-cluster`) trusted the same way, with no axiom of their own:
+# nothing is claimed about them. Not translated: the first fetches the cluster from its peers over HTTP and checks
+# version compatibility (`GetClusterFromRemotePeers`, `isCompatibleWithCluster`) over `config`'s and
+# `membership`'s names-only checks (`VerifyJoinExisting`, `ValidateClusterAndAssignIDs`); the second is
+# `serverstorage.CreateConfigChangeEnts`/`GetEffectiveNodeIDsFromWALEntries` (server/storage/util.go), names only.
+# Until then names-only, translate-closure rows.
-  "EtcdServer.monitorStorageVersion", "EtcdServer.rangeStream", "EtcdServer.leaseTimeToLive"]
+  "EtcdServer.monitorStorageVersion", "EtcdServer.rangeStream", "EtcdServer.leaseTimeToLive",
+  "bootstrapExistingClusterNoWAL", "bootstrappedWAL.NewConfigChangeEntries"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `JoinCluster` (discovery.go:130, `bootstrapNewClusterNoWAL`'s on its discovery
+# branch) trusted: an `opaque` body (TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/v3discovery.lean), the same in
+# every semantics instance, to which the `Assumptions` pin the table entry; nothing is claimed about it. Not
+# translated: a `clientv3` network client of the discovery service. Until then names-only, a translate-closure row.
+trusted = ["JoinCluster"]
+
-trusted = ["Record.Reset", "init.0"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `(*Snapshot).String` (record.pb.go:104, `protoimpl.X.MessageStringOf(x)`,
+# protobuf reflection), which `ValidateSnapshotForWrite`'s error messages call (record.go:47-54): an `opaque` body
+# (the same file), to which the `Assumptions` pin the table entry; nothing is claimed about it. Until then
+# names-only (`!*.String` above), a translate-closure row.
+trusted = ["Record.Reset", "init.0", "Snapshot.String"]
-trusted = ["Mmap", "Munmap", "Madvise", "Fallocate", "FcntlFlock"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `Mlock`, `Munlock` (x/sys v0.48.0 `unix/zsyscall_linux.go:1926`, `:1968`:
+# the `mlock`/`munlock` system calls), which bbolt's `mlock`/`munlock` call (`mlock_unix.go:14`, `:32`; only with the
+# `Mlock` option): `opaque` bodies (TrustedCode/golang_org/x/sys/unix.lean), to which the `Assumptions` pin the
+# table entries; nothing is claimed about them. Until then names-only, translate-closure rows.
+trusted = ["Mmap", "Munmap", "Madvise", "Fallocate", "FcntlFlock", "Mlock", "Munlock"]
-# `IsAbs`, `VolumeName` (empty on Unix), `FromSlash` (the identity on Unix: `replaceStringByte`,
-# which it never reaches there, stays names-only), and `errInvalidPath` (what importing it runs).
+# `IsAbs`, `VolumeName` (empty on Unix), `FromSlash` (the identity on Unix), and `errInvalidPath` (what
+# importing it runs). (etcd-grove#94 pinC boot, 2026-12-16) `replaceStringByte` (path.go:191, over
+# `stringslite.IndexByte`), which `FromSlash` never reaches on Unix (path.go:185): with its body, so that
+# `FromSlash`'s callee is pinned; until then names-only, a translate-closure row.
-  "IsAbs", "errInvalidPath", "Separator"]
+  "IsAbs", "errInvalidPath", "Separator", "replaceStringByte"]
-# branches `url.Parse.spec`'s premise excludes (`Proof/net/url/Defs.lean`, `parseOk`). No package
-# translated here imports this one, so its initializer never runs.
+# branches `url.Parse.spec`'s premise excludes (`Proof/net/url/Defs.lean`, `parseOk`).
+# (etcd-grove#94 pinC boot, 2026-12-16) `net/url` imports it (`Code/net/url.toml`), so that its
+# `Assumptions` pin the two methods `parseHost` calls, `Setting.Value` (godebug.go:157) and
+# `Setting.IncNonDefault` (godebug.go:121): `opaque` bodies (TrustedCode/internal/godebug.lean), the same in
+# every semantics instance; nothing is claimed about them. Until then names-only, translate-closure rows of
+# every axiom whose classes pin `parseHost`. The package's `init` (godebug.go:217: the runtime hooks
+# `setUpdate(update)`, `setNewIncNonDefault(newIncNonDefault)`, `go:linkname`s with no Go body), which
+# importing it now runs, is trusted too: a model that does nothing (the same file says why that is faithful).
+# The package variables (`cache`, `empty`, `updateMu`, `stderr`) have no initializer.
+trusted = ["Setting.Value", "Setting.IncNonDefault", "init.0"]
-trusted = ["CopyFileRange", "Splice", "newPoolPipe"]
+# (etcd-grove#94 pinC boot, 2026-12-16) `FD.SetBlocking` (fd_unix.go:121: `incref`, the `isBlocking` store,
+# `syscall.SetNonblock(fd.Sysfd, false)`, i.e. `fcntl`), which `os`'s translated `File.fd` calls on a non-blocking file
+# (os/file_unix.go:81): an `opaque` body, the same way; nothing is claimed about it. Until then names-only, a
+# translate-closure row.
+trusted = ["CopyFileRange", "Splice", "newPoolPipe", "FD.SetBlocking"]
-# branches `url.Parse.spec`'s premise excludes (`Proof/net/url/Defs.lean`, `parseOk`). No package
-# translated here imports this one, so its initializer never runs.
+# branches `url.Parse.spec`'s premise excludes (`Proof/net/url/Defs.lean`, `parseOk`).
+# (etcd-grove#94 pinC boot, 2026-12-16) `net/url` imports it (`Code/net/url.toml`), so that its
+# `Assumptions` pin the two functions `parseHost` calls, `ParseAddr` (netip.go:114) and `Addr.Is4`
+# (netip.go:460): `opaque` bodies (TrustedCode/net/netip.lean), the same in every semantics instance;
+# nothing is claimed about them. Until then names-only, translate-closure rows of every axiom whose classes
+# pin `parseHost`. Importing it now runs its initializer: the two sentinels below are `[[skip]]`ped.
+trusted = ["ParseAddr", "Addr.Is4"]
+
+# --- skipped package variables (mit-pdos/etcd-grove#23) ---
+# Not translated: no Lean name, no initializer, no allocation (goose `[[skip]]`). goose refuses a reference to
+# one from translated code, so no verified code reads them; the reason says why not running the initializer is
+# unobservable.
+[[skip]]
+names = ["z4", "z6noz"]
+reason = """
+`z4 = unique.Make(addrDetail{})` and `z6noz = unique.Make(addrDetail{isV6: true})` (netip.go:69-70), the
+sentinel `Addr.z` values: `unique.Make` of a constant struct interns it in `unique`'s global map and returns its
+handle. Each terminates and cannot panic; its only effect beyond its variable is the interning, which only a later
+`unique.Make` of an equal value observes (it returns the same handle), and only netip's own functions make
+`addrDetail` handles, none of them translated (`ParseAddr`, `Addr.Is4` are `opaque`). Nothing translated reads
+either variable."""
+# --- end of skipped package variables ---
+# (etcd-grove#94 pinC boot, 2026-12-16) `internal/godebug` and `net/netip` imported after all, so that `net/url`'s
+# `Assumptions` pin the four names `parseHost` calls (`godebug.Setting.Value`/`IncNonDefault`,
+# `netip.ParseAddr`/`Addr.Is4`, trusted `opaque` bodies in those packages; until then names-only, translate-closure
+# rows of every axiom whose classes pin `parseHost`). Their initializers now run: `internal/godebug`'s `init` is a
+# trusted model that does nothing (TrustedCode/internal/godebug.lean) and `net/netip`'s two `unique.Make` sentinels
+# are `[[skip]]`ped (Code/net/netip.toml).
-imports = ["!*", "strings", "errors", "fmt"]
+imports = ["!*", "strings", "errors", "fmt", "internal/godebug", "net/netip"]
-  "Getpagesize"]
+  "Getpagesize",
+  # (etcd-grove#94 pinC boot, 2026-12-16) `setStickyBit` (file.go:351: `Stat`, then `Chmod`, names only), which the
+  # translated `Mkdir` calls only when `!supportsCreateWithStickyBit` (file.go:338; false on Linux,
+  # sticky_notbsd.go:9), and `Getwd` (getwd.go:26: `$PWD` checked against `.` by `stat`, else `syscall.Getwd`), which
+  # `path/filepath`'s translated `unixAbs` calls: `opaque` bodies (TrustedCode/os.lean); nothing is claimed about
+  # them. Until then names-only, translate-closure rows.
+  "setStickyBit", "Getwd"]
```

## Result (VM full run, 2026-12-16)

`lake build` completed (78419 jobs); `etc/pin-check.py --check`: 0 new findings, the 72 baseline rows stale (cleared).
`etc/tcb-report.py --check`: the new opaques listed above as NEW in the trust base, and CHANGED fingerprints of axioms
whose classes reach the changed `Assumptions` (`net/url`'s, `etcdserver`'s, ...): the baselines are the lead's to update.
Also regenerated: `etc/gen-init.py` (godebug/netip `Init.lean`, url's, the `PkgTable`s), `etc/gen-specs-pkginit.py`
(SpecPlan url), `etc/copy-part.py` (RaftNoAx walpb), `etc/gen-gryff-boot.py`, `etc/gen-driver-boottable.py`.
