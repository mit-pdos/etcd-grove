/-
**The snapshot directory's restart prefix of `bootstrapSnapshot` after a crash, over the prefix's handle**
(`server/etcdserver/bootstrap.go:214-254` at the etcd pin; bootstrap restart S5, gap G3, 2026-12-03, a named `?` law
by the coordinator's decision, widened the same day to the whole prefix, option (i); F1 option 2, 2026-12-04, #50
7420468359 (coordinator-E: the crash route) and 7422122844: over `snapDirPre`, ledger 2026-12-04): `TouchDirAll(cfg.Logger,
cfg.SnapDir())` and the three `fileutil.RemoveMatchFile(cfg.Logger, cfg.SnapDir(), mf)` calls of a restart, where
the snapshot directory `sd` exists and its invariant has the claim on all of its names but the canonical ones
(`snap.snapDirOwnAt`: `osNames J (.except snapDirNames) (DFrac.own 1) h`, with `sd`'s spine and call permission),
**pinned**: the caller holds the prefix's handle (`snapDirPre`, which a crash image gives: the other half of the pin on
the claim's history, and the prefix's token, which excludes the open handle `snapDirInvH`, so no snapshot axiom runs
on the claim meanwhile), and gets it back. Two triples:
* **`TouchDirAll(lg, sd)`** returns nil or an error that can be read (`errReadable`: on one, `bootstrapSnapshot`
  passes it to `lg.Fatal`), the prefix's handle back, and changes nothing the invariant's holders see;
* **`RemoveMatchFile(lg, sd, mf)`**, `mf` returning true only on names outside `snap.snapDirNames` and other than
  `.touch` (F1, 2026-12-04: the one name `snap.snapDirOwn`'s no-directory fact leaves out, #50 7402686018), returns
  some error (which `bootstrapSnapshot` only logs), the prefix's handle back, and changes nothing the invariant's
  holders see.

The graceful route's prefix, where the open handle is all a stopped server's image holds, is a separate law
(`bootstrapSnapDirCleanOpen.spec`).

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

Phase B of F1 option 2 (2026-12-04, session fd2397cc): **proved** (`bootstrapSnapDirClean.wp_proof`,
`Proof/.../etcdserver/bootstrapSnapDirClean.lean`): the first triple is `snapSteps.bootstrapSnapDirClean.touch_holds`
(`SnapDirCleanTouch.lean`, over the pinned steps of `SnapDirSteps.lean`, `SnapDirTouch.lean`, `SnapDirRemove.lean`,
`SnapDirProbe.lean`), the second `snapSteps.bootstrapSnapDirClean.remove_holds` (`SnapDirRemoveMatch.lean`, over the
pinned `ReadDir` of `SnapDirReadDir.lean`): `RemoveMatchFile`'s `filepath.Join(sd, name)` of a name `ReadDir` returns fits
`filepath.Join.spec`'s bound because every name of the claim is at most 255 bytes (`snap.snapDirOwnAt`'s name-length
fact, coordinator-E #50 7426054433; ledger 2026-12-04). Not linked: its caller `bootstrapSnapshot` is `?` in
`etc/link-lean-first-server.txt` (its `TouchDirAll`/`RemoveMatchFile` callees are linked in the WAL Link only). Over the open handle (`snapDirInvH`, the graceful route's
`bootstrapSnapDirCleanOpen.spec`) it is not provable over today's file extension (#50 7417929881, coordinator-E's
decision 7420228192: a named `?` law in the server's link). The steps that change nothing (`Stat`, the sync,
`ReadDir` at a split-off `.only []`, an `unlink`/`rmdir` of an absent name) go through inside one opening each; a
step that creates or removes a name does not. Each attempt is two extension steps, `CallBegin` (fixing the call's
start `s0`) and then the step, and every write step of the shared mode needs the claim's history below `s0`
(`wp_osUnlinkSN`'s `h.next ≤ s0`, `Proof/os/UnlinkN.lean`; `wp_logStepSWGQ`'s `hnext`,
`GooseLang/Ext/Fs/TreeSharedLog.lean`); between the two openings, another holder of `snapDirInvH` (`SaveDBFrom`'s
axiom) may log on the claim. On a graceful restart that is real in Go only before the driver's drain
(`examples/etcd/restart`'s `raftSwap.close`, Upamanyu's approval #50 7420300151); after it the route is sequential
in Go but stays unproved, because its open witness `snapDirOpen` is persistent. The crash route is this spec, over
`snapDirPre` (coordinator-E's option 2, 7420468359): with the pin the history is the caller's `h` from `CallBegin`
on (each opening of the invariant agrees with the caller's half, and `snapDirOpen_excl` rules out the open
witness; a step updates both halves), so each step is one opening of the invariant at the claim held whole
(`wp_osUnlinkSN`, `wp_osRmdirSN_none`, the create-and-truncate of `.touch`); then `TouchDirAll` and
`RemoveMatchFile`'s loop (sized 600-1000 lines, #50 7420501522). Not linked (`bootstrapSnapshot.wp_proof`'s
hypothesis; `bootstrapSnapshot` is `?` in `etc/link-lean-first-server.txt`). Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Spec.errors.ErrReadable
public import Spec.go_uber_org.zap.Defs
public import Spec.path.filepath.Join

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

/-- **The prefix's two triples over a handle `H` of the snapshot directory, given back** (F1 option 2, 2026-12-04):
the shape of this law (`H := snapDirPre`) and of the graceful route's (`bootstrapSnapDirCleanOpen.spec`, `H :=
snapDirInvH`), so that `bootstrapSnapshot`'s restart arm is proved once over either. -/
abbrev bootstrapSnapDirClean.specAt
    (H : GoString → GName → (w64 → backend.Data → IProp GF) → (w64 → IProp GF) → IProp GF) : Prop :=
  (∀ (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        backend.onFs Fs.osAboveInv ∗ H sd γd img Rm }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg)) (Val #sd))
    {{ (err : GoInterface), RET #err; errReadableOrNil err ∗ H sd γd img Rm }}) ∧
  (∀ (lg : Loc) (sd : GoString) (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)
      (mf : GoFunc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        H sd γd img Rm ∗
        □ (∀ s : GoString, {{ True }} (App (Val #mf) (Val #s))
            {{ (b : Bool), RET #b; ⌜b = true → s ∉ snap.snapDirNames ∧ s ≠ go!".touch"⌝ }}) }}
      (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.RemoveMatchFile)) (Val #lg))
        (Val #sd)) (Val #mf))
    {{ (err : GoInterface), RET #err; H sd γd img Rm }})

/-- See the file header: the two triples over the prefix's handle, with `sd` short enough that `filepath.Join(sd,
name)` of a name fits the model's string bound (`filepath.Join.spec`; ledger 2026-12-04, "the crash route's prefix law
bounds the snapshot directory's length"). -/
abbrev bootstrapSnapDirClean.spec : Prop :=
  -- (row 6b-2, 2026-12-19) at every publication capability `C` the prefix's handle carries
  ∀ C : IProp GF, bootstrapSnapDirClean.specAt (GF := GF) (hG := hG)
    (fun sd γd img Rm => iprop(snapDirPre sd γd img Rm C ∗ ⌜sd.length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax⌝))

end spec

end EtcdGrove
end Perennial
