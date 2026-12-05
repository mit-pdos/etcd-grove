/-
**The snapshot directory's restart prefix of `bootstrapSnapshot` after a graceful stop, over the open handle: a named
`?` law of the temporary restart workload** (F1 option 2, 2026-12-04, coordinator-E's decision on #50 7420468359;
ledger 2026-12-04). Until then `bootstrapSnapDirClean.spec`'s text, which is now the crash route's, over the prefix's
handle `snapDirPre`.

**Why it is here, and when it goes.** A graceful restart (`examples/etcd/restart`'s `restartMember`) gets only the open
handle `snapDirInvH` from the stopped server's image (`srvDiskImageAt`), whose witness `snapDirOpen` is persistent: a
stopped generation's handlers keep it, so nothing in the logic excludes a concurrent `SaveDBFrom` on the claim during
the prefix, and the clean is unprovable here (#50 7417929881, 7420186820). In Go the prefix is sequential: the
restart workload's driver drains the old generation's handlers before the new `NewServer` (the drain coordinator-E
asked for, 7420468359), so no other thread touches `member/snap` meanwhile. This law is the graceful route of a
temporary workload, not part of `NewServer`'s spec: **delete it when the real crash-safe workload exercises clean
restarts and proves the graceful route without it** (through the prefix's handle, as the crash route does).

(The original header, of `bootstrapSnapDirClean.spec` before F1 option 2.) `TouchDirAll(cfg.Logger,
cfg.SnapDir())` and the three `fileutil.RemoveMatchFile(cfg.Logger, cfg.SnapDir(), mf)` calls of a restart, where
the snapshot directory `sd` exists and its invariant (`snapDirInvH`, which a restart's image holds) has the claim on
all of its names but the canonical ones (`snap.snapDirOwn`: `osNames J (.except snapDirNames) (DFrac.own 1) h`, with
`sd`'s spine and call permission). Two triples:
* **`TouchDirAll(lg, sd)`** returns some error (on one, `bootstrapSnapshot` calls `lg.Fatal`) and changes nothing
  the invariant's holders see;
* **`RemoveMatchFile(lg, sd, mf)`**, `mf` returning true only on names outside `snap.snapDirNames` and other than
  `.touch` (F1, 2026-12-04: the one name `snap.snapDirOwn`'s no-directory fact leaves out, #50 7402686018), returns
  some error (which `bootstrapSnapshot` only logs) and changes nothing the invariant's holders see.

Why it is true of Go. `TouchDirAll` (`client/pkg/fileutil/fileutil.go`) of the existing directory: `Exist(sd)`
(`os.Stat`), `CheckDirPermission` (at most a warning), the sync of the parent directory, then `IsDirWriteable(sd)`: `os.WriteFile(sd/.touch, "", 0600)` (`O_CREATE|O_TRUNC`: a leftover `.touch` from an earlier
crash is truncated) and `os.Remove(sd/.touch)`. `.touch` is not a canonical name, so it is the invariant's
`snapDirOwn` claim's, which no one else holds. `RemoveMatchFile` (`fileutil.go:176-205`): `Exist(dir)` (`os.Stat`),
`ReadDir(dir)`, then for each name `mf` accepts `os.Remove(dir/name)`, collecting the failures. The three
predicates `bootstrapSnapshot` passes are `strings.HasPrefix(name, "tmp")`, `strings.HasPrefix(strings.ToLower(name),
"db.tmp")` and `strings.HasSuffix(strings.ToLower(name), ".snap")`: none accepts `db` or `<16 hex>.snap.db`
(`BootSnapNames.lean`), so every name removed is one the invariant's `snapDirOwn` claims, and nothing the
invariant's body (`snapDirBody`: the canonical `.snap.db` files) or the backend's `fileHolds` (`db`) holds is
touched. `os.Remove` (this repository's model, `TrustedCode/os.lean`: `unlink(2)`, then `rmdir(2)` on failure, each
retried on `EINTR`) of such a name: a file is unlinked; a directory is removed if empty (else `ENOTEMPTY`, an error);
a name gone meanwhile fails with `ENOENT`. Each step is atomic on the claim inside the invariant.

Unproved in the logic (see above): every step that writes a name of the claim needs the claim's history below the
call's start across the call (`wp_osUnlinkSN`'s `h.next ≤ s0`), which the open handle cannot give. Not linked
(`bootstrapSnapshot.wp_proof`'s hypothesis). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Spec.go_uber_org.zap.Defs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header: the two triples of `bootstrapSnapDirClean.specAt` over the open handle (until F1 option 2,
`bootstrapSnapDirClean.spec`'s, whose posts were `True`: the handle is persistent). -/
abbrev bootstrapSnapDirCleanOpen.spec : Prop :=
  bootstrapSnapDirClean.specAt (GF := GF) (hG := hG) (fun sd γd img Rm => snapDirInvH sd γd img Rm)

end spec

end EtcdGrove
end Perennial
