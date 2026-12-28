/-
`bootstrapSnapshot(cfg)` (`bootstrap.go:214-257` at the etcd pin `edc800c6f`; names-only, a callee of
`bootstrap`'s proof, `?` in the server's link until stage 4 proves it). Lean-first; claim #34, stage 3
(2026-11-23), `notes/bootstrap-proof-plan.md` §7.3. Its vocabulary: `Proof/.../etcdserver/BootParts.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootParts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net
public import Proof.os.NamesLend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TmpClaim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapDirClean

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **How `bootstrapSnapshot` is called** (hNS H7 N2, 2026-12-09, ledger "N2 B2-lent"): at a restart (`.restart`, the
snapshot directory's handle at `γd img Rm`), or at a first start with the member directory's claim on `snap` lent
(`.lent`): the roots `R`, the member directory `jm` and its spine's fraction `qm`, code's fraction `q` of the claim
`(jm, .only [snap])` at `hm` and its lender's `r`, `Ld`, `LdJ` (`osNamesLendMk`), the snapshot directory as found:
none (`sn = none`), or `(js, hs)` left by an earlier attempt, and a log bound `nl` the call commits (D31). (Data/K1
lead 33, ledger "store-held mode, (d)") Or held (`.held`): the snapshot directory exists and its holder's handle `H`
(at `γd img Rm`) satisfies the prefix's two triples (`bootstrapSnapDirClean.specAt H`), as `snapDirPre` and the open
handle do; the born store's pin of its raw directory is one. -/
inductive BootSnapMode (GF : BundledGFunctors)
  | restart (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (C : IProp GF)
  | lent (R : Fs.Roots) (jm : Fs.Ino) (qm : Qp) (hm : Fs.NamesH) (sn : Option (Fs.Ino × Fs.NamesH)) (nl : Nat)
      (q r : Qp) (Ld : Fs.NamesH → IProp GF) (LdJ : Fs.Ino → Fs.NamesH → IProp GF)
  | held (H : GoString → GName → (w64 → backend.Data → IProp GF) → (w64 → IProp GF) → IProp GF) (γd : GName)
      (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF)

section pre
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The snapshot directory as a first start finds it**: `snap` names nothing; or the directory `js`, holding at most
`.touch` and `db` (`db` nothing or a file), code's half of its claim with the lender's state and its `.touch`. -/
def bootSnapPre (hm : Fs.NamesH) (LdJ : Fs.Ino → Fs.NamesH → IProp GF) :
    Option (Fs.Ino × Fs.NamesH) → IProp GF
  | none => iprop(⌜hm.cur !! go!"snap" = none⌝)
  | some (js, hs) => iprop(⌜hm.cur !! go!"snap" = some (.dir js) ∧
        (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
        (hs.cur !! go!"db" = none ∨ ∃ i, hs.cur !! go!"db" = some (.file i))⌝ ∗
      Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ LdJ js hs ∗ WalFs.tmpEnt (hs.cur !! go!".touch"))

end pre

/-- **What `db` names after the call**: nothing in a new directory, what it named before in a found one. -/
def bootSnapDb (hs : Fs.NamesH) : Option (Fs.Ino × Fs.NamesH) → Prop
  | none => hs.cur !! go!"db" = none
  | some (_, hs0) => hs.cur !! go!"db" = hs0.cur !! go!"db"

/-- **`bootstrapSnapshot(cfg)`, at a restart (`.restart`) or at a first start (`.lent`)** (hNS H7 N2 rev. 3, approved
text with C1 (a); ledger "N2 B2-lent", 2026-12-09).

*First start* (`.lent`): the member directory `jm` (its spine at `qm`, its whole call permission), code's fraction `q`
of the claim `(jm, .only [snap])` at `hm` with its lender (`osNamesLendMk`: the `mkdir` of `snap` and the probe in the
new directory), the snapshot directory as found (`bootSnapPre`), a data directory that fits. The post: the snapshotter
of the snapshot directory, and `snap` naming the directory `js` (the found one, or a new one), code's half of its claim
at `hs` with the lender's state, holding at most `.touch` (nothing) and `db` (as before, or nothing in a new one), the
member claim back at `hm'` with the lender's state (at `hm` itself when the directory was found), and the commit bound
`n`, past the member claim's entries in both cases (a found directory's: `TouchDirAll`'s `syncDir` of its parent; #92
item 7 undid amendment A1) and past the given log bound `nl` (D31, #92 7611953181: the parent's `syncDir`,
client/pkg/fileutil/fileutil.go:61/:83 at ffcd2bf6, commits the log's prefix), and (C1 (a)) past every non-`.touch` writer of a new `js` when the call made the directory. What the old `fresh` arm gave (`snapFreeAll`, `fileFree`, `snapDirOwn`,
`srvRestartDirs`) its callers now rebuild from this post (`bootSnap.snapDir_carve`).

*Held* (Data/K1 lead 33): a handle `H` of the existing directory satisfying the prefix's two triples, and the
file system's above-root invariant; the snapshotter, and `H` back (the restart arm's proof, which is generic in the
handle).

*Restart*: the snapshot directory's invariant (`snapDirInvH` of `config.snapDirOf DataDir`) or its prefix
(`snapDirPre`, a crash image's), and the file system's above-root invariant; the snapshotter, and the open handle at
the same names. (row 6b-2, 2026-12-19) With a capability `C`: the prefix's publication's (`snapDirPre … C`, given at
its end by `snapDirPre_open`), or the caller's own, lent with the open handle (a graceful stop's defragmentation
names). (2026-12-03: the restart arm needs only `DataDir`'s length below `2^60`.)

Why it is true of Go: `TouchDirAll(cfg.SnapDir())` (`:215`) makes `DataDir/member/snap` (`SnapDir()` is
`filepath.Join(MemberDir(), "snap")`, `config.go:309`) or probes the existing one, or fails, and then `lg.Fatal` does
not return; the three `RemoveMatchFile`s (`:223-254`) list the directory and remove nothing (its names are `.touch`
and `db`, which none of the three matchers accepts; an error only logs); `snap.New(cfg.Logger, cfg.SnapDir())`
(`:256`) returns the snapshotter with `dir` the snapshot directory. At a restart the directory exists and
`bootstrapSnapDirClean.spec` is the prefix's law. No error result. -/
abbrev bootstrapSnapshot.specAt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : BootSnapMode GF) : Prop :=
  cfg.DataDir'.length < 2 ^ 60 →
  (match m with | .lent .. => Fs.DirFits cfg.DataDir' | .restart .. => True | .held .. => True) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (match m with
       | .restart γd img Rm C =>
          (snapDirPre (config.snapDirOf cfg.DataDir') γd img Rm C ∨
            snapDirReopen (config.snapDirOf cfg.DataDir') γd img Rm C) ∗ backend.onFs Fs.osAboveInv
       | .held H γd img Rm =>
          ⌜bootstrapSnapDirClean.specAt H⌝ ∗ H (config.snapDirOf cfg.DataDir') γd img Rm ∗
            backend.onFs Fs.osAboveInv
       | .lent R jm qm hm sn nl q r Ld LdJ =>
          backend.onFs iprop(⌜q + r = 1⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own qm) jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.only [go!"snap"]) (DFrac.own q) hm ∗ Ld hm ∗
            osNamesLendMk jm (.only [go!"snap"]) r go!"snap" Ld LdJ ∗ bootSnapPre hm LdJ sn ∗ Fs.osLogLb nl)) }}
    (App (Val (@! bootstrapSnapshot)) (Val #cfg))
  {{ (ss : Loc), RET #ss;
      snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
      (match m with
       | .restart γd img Rm C => snapDirInvH (config.snapDirOf cfg.DataDir') γd img Rm ∗ snapDirAll γd ∗ C
       | .held H γd img Rm => H (config.snapDirOf cfg.DataDir') γd img Rm
       | .lent R jm qm hm sn nl q r Ld LdJ =>
          backend.onFs iprop(∃ (hm' : Fs.NamesH) (js : Fs.Ino) (hs : Fs.NamesH) (n : Nat),
            ⌜hm'.cur !! go!"snap" = some (.dir js) ∧
              (∀ p, sn = some p → js = p.1) ∧
              hm'.next ≤ n ∧ nl ≤ n ∧ (∀ p, sn = some p → hm' = hm) ∧
              -- (C1 (a)) a new directory's every non-`.touch` writer below the commit bound
              (sn = none → ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < n) ∧
              hs.cur !! go!".touch" = none ∧ (∀ b, (hs.cur !! b).isSome → b ∈ [go!".touch", go!"db"]) ∧
              bootSnapDb hs sn⌝ ∗
            Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗
            Fs.osPathS R (path.joinModel [cfg.DataDir', go!"member"]) (DFrac.own qm) jm ∗
            Fs.osCallPerm (Fs.callKey R (path.joinModel [cfg.DataDir', go!"member"])) 1 ∗
            Fs.osNames jm (.only [go!"snap"]) (DFrac.own q) hm' ∗ Ld hm' ∗
            Fs.osNames js (.except []) (DFrac.own (1 : Qp).half) hs ∗ LdJ js hs ∗ Fs.osCommitLb n)) }}

/-- **`bootstrapSnapshot(cfg)`** in every mode: `bootstrapSnapshot.specAt` (above) at each configuration and mode. -/
abbrev bootstrapSnapshot.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (m : BootSnapMode GF), bootstrapSnapshot.specAt cfg m

end spec

end EtcdGrove
end Perennial
