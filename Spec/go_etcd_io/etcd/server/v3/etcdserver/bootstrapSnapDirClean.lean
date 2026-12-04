/-
**The snapshot directory's restart prefix of `bootstrapSnapshot`, over the snapshot directory's invariant**
(`server/etcdserver/bootstrap.go:214-254` at the etcd pin; bootstrap restart S5, gap G3, 2026-12-03, a named `?` law
by the coordinator's decision, widened the same day to the whole prefix, option (i)): `TouchDirAll(cfg.Logger,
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

Not proved: the claim is the invariant's for good, so every step must be taken inside one opening of it, while the
model's specs of these calls (`TouchDirAll.specExisting`, `IsDirWriteable.spec`/`specFile`, `os.WriteFile`'s,
`os.Remove`'s, `Spec/os/Remove.lean`, `RemoveN.lean`) need the caller to hold a fraction of the claim across the
call. **F1** discharges it: a shared-mode `os.Remove` spec with the claim entirely in the atomic update, for every
entry kind (proved in `Proof/os` over `UnlinkN`'s unlink and rmdir steps; sized 500-800 lines), and the same for a
shared-mode `os.WriteFile` of an existing or absent name (over `os.OpenFile.wp_truncS`/`specCreateTruncS`'s steps),
then this law over them (`Stat`'s and the sync's steps need no claim; `ReadDir` at the claim `.only []` split
off inside one opening, `osNames_split` at `[]`; the loop; the closures; sized 400-600 lines). `?` in the server's
link (`etc/link-lean-first-server.txt`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Spec.go_uber_org.zap.Defs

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

/-- See the file header. -/
abbrev bootstrapSnapDirClean.spec : Prop :=
  (∀ (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        backend.onFs Fs.osAboveInv ∗ snapDirInvH sd γd img Rm }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #sd))
    {{ (err : GoInterface), RET #err; True }}) ∧
  (∀ (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
      (mf : GoFunc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        snapDirInvH sd γd img Rm ∗
        □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s))
            {{ (b : Bool), RET #b; ⌜b = true → s ∉ snap.snapDirNames ∧ s ≠ go!".touch"⌝ }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
        (Val #sd)) (Val #mf))
    {{ (err : GoInterface), RET #err; True }})

end spec

end EtcdGrove
end Perennial
