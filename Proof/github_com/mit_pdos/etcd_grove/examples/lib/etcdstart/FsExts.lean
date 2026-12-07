/- Lean-first (no Rocq counterpart).

# The etcd examples' extensions: the request ids' issue record and Linux files (2026-11-15)

Since the WAL's integration into the main tree (branch `wal-lean`), `fileutil` is translated with
its bodies, and its package initializer runs its `init` (lock_linux.go): the `F_OFD_GETLK` probe
through `syscall.FcntlFlock`, whose model is over the Linux file extension (`fsExt`,
`GooseLang/Ext/Fs`). Every etcd program's initialization reaches it through the server, so its
`wp_initialize'` takes `[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]`, and the etcd examples'
closed theorems (`examples/{etcd,k8s}/*/Adequacy.lean`) run over this list of extensions instead of
`TrivialExt.lean`'s `trivialExts` (`[idIssueExt]`): `[idIssueExt, fsExt]`, the extension's own
semantics restricted by `etcdSQ` (`etcdFsSem`: no file I/O error, no error of `flock`, `mmap`,
`munmap`; S3e, 2026-11-17) and ghost state, as the osfs programs' results do
(`GooseLang/Ext/Fs/Adequacy.lean`'s `fsExts`). Their assumption on the file extension's initial state is
`FsInit` (the files as on disk, the roots well formed): each says that the program runs on a real file
system (the user's decision (A), 2026-11-15, `notes/wal-units/lean-integration.md`, session 3).

**The semantics: the file system does not fail** (S3e's `etcdSQ`; since wal-link P2, 2026-11-19, the
server's WAL is the real WAL over the file extension, layer 1, whose no-error specs use the `NoIoErr`
half: `etcdFsExts_sat`, `notes/wal-link-scope.md` §3.4 P2). It is an assumption on the environment,
which every closed theorem over these extensions states by being about this semantics: the theorems are
about the runs in which no file system call that can succeed fails. The specs hold over it
(`etcdFsSemOk`).
-/
module

public import Perennial.GooseLang.Ext.Reflect.Specs
public import Perennial.GooseLang.Ext.Clock.Specs
public import GooseLang.Ext.IdIssue.Specs
public import GooseLang.Ext.Fs.Ghost
public import GooseLang.Ext.Fs.SemOk
public import GooseLang.Ext.Fs.Adequacy
public import GooseLang.Ext.Fs.NoIoErr
public import GooseLang.Ext.Fs.NoMapLockErr
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Spec.go_etcd_io.bbolt.CrashAssumption
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.W1
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Codec
public import GooseLang.Ext.Fs.EnvAssumption
public import GooseLang.Ext.Fs.Stall

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- **The etcd examples' extensions**: the request ids' issue record (`idutil`'s `Generator.Next`)
and the Linux file extension (`fileutil`'s package initializer). Last, Go's reflection (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls), as for every Go program. -/
@[reducible] def etcdFsExts : GooseExts := ⟨[idIssueExt, Fs.fsExt, reflectExt, clockExt]⟩

attribute [local instance] etcdFsExts

/-- **Every file and every path** (an `IoSet` covering all of them). -/
def allIo : Fs.IoSet := ⟨fun _ _ => True, fun _ => True⟩

/-- **The file system does not fail** (S3e, 2026-11-17, `notes/bbolt-integration-plan.md`, D-I5): no
I/O error (`NoIoErr`) and no error of `flock`, `mmap`, `munmap` (`NoMapLockErr`) on any file or path:
the assumption on steps of the etcd examples' closed theorems (the user's accepted "file I/O does not
fail" assumption), which bbolt's error-free `Open` and `Close` need (the backend's `theFs` packs it,
`FsNoErrAll`). -/
abbrev etcdSQ : Fs.StepAssumption := Fs.StepAssumption.and (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)

/-- `etcdFsSem`'s crash assumption: two conjuncts.
* (C★, 2026-11-29) **bbolt's crash assumption for the files named `db`** (`bbolt.BoltCrashDb`: a meta page of such a
  file that validates after a crash is not torn; trusted, a property of etcd's programs, see its docstring and
  `notes/axiom-review/cstar-independent.md`).
* (2026-12-03, the user's decision) **the WAL's `W1` at etcd's codec** (`WalFs.W1 walCodec`, `wal/W1.lean`): every
  frame a fresh WAL reader accepts in the `.wal` files of a directory of the crashed tree has its core (but bytes
  8-9, its record's `Type` field) as of one moment: the last sync, or one change since it (no CRC-32C collision on a
  torn frame; the WAL theorem's crash filter `tQ`, `notes/axiom-review/w1-etcdfssem.md`). Semantics example:
  `examples/osfs/semantics/assumption_w1_one_moment.go`.
Until C★ none (`True`). Satisfiable at every crash (`etcdCQ_exists`: the crash keeping every file as of its last
sync satisfies both). **Guard (C★ review F4, and W1's):** both conjuncts are properties of the programs run under
`etcdFsSem`: a program run under it must name no file `db` but bbolt's database opened writable and syncing, or a
file synced before it is renamed onto `db`, and write no `.wal` file but through etcd's WAL encoder. True of every
program under it today (`mvccfull`'s files are `*-N.db`); a new program under `etcdFsSem` must be checked against
them. -/
abbrev etcdCQ : Fs.OsState → Fs.OsState → Prop := fun st st' => bbolt.BoltCrashDb st st' ∧ WalFs.W1 walCodec st st'

/-- **The crash that leaves every named file as of its last sync satisfies `W1`** (whatever the codec): an accepted
frame's core lies in the file (`acceptsFiles_bound`), and below a file's size `Tests.durFile` holds each byte's
candidate of stamp 0. -/
theorem w1_durCrash (C : WalEnc.WalCodec) (st st' : Fs.OsState) : WalFs.W1 C st (Fs.Tests.durCrash st st') := by
  intro j d _ k is fs p hp i f f' hi hf hf'
  obtain ⟨x, hx, hb⟩ := WalFs.acceptsFiles_bound C _ _ p hp
  rw [List.getElem?_map, hi] at hx
  simp only [Option.map_some, Option.some.injEq] at hx
  subst hx
  have hd := hf'
  rw [Fs.Tests.durCrash_files] at hd
  split at hd
  · rw [hf] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    refine Or.inl (fun b hB => ?_)
    have hlen : (WalFs.contentsOf (Fs.Tests.durCrash st st').fs.files i).length = f.size := by
      simp [WalFs.contentsOf, hf', Fs.OsFile.contents, Fs.Tests.durFile, Fs.OsFile.ofDisk]
    have hfs : fs.getD p.1 [] = WalFs.contentsOf (Fs.Tests.durCrash st st').fs.files i := by
      simp only [fs, List.getD_eq_getElem?_getD, List.getElem?_map, hi, Option.map_some, Option.getD_some]
    have hbs : b < f.size := by
      obtain ⟨-, h2, -⟩ := hB
      rw [hfs] at h2
      omega
    have hpg : Fs.pageIn f.size b = true := by
      simp only [Fs.pageIn, decide_eq_true_eq]
      omega
    simp only [Fs.Tests.durFile, Fs.OsFile.ofDisk, Fs.diskByte, hpg, ite_true]
  · cases hd

/-- **`etcdCQ` is never vacuous at a crash** (C★'s F3): from every reachable state with a machine crash, some
crash satisfies it (`Tests.durCrash`: `bbolt.boltCrashWhole_durCrash`, `w1_durCrash`). -/
theorem etcdCQ_exists {st st' : Fs.OsState} (hok : Fs.Tests.CacheOk st) (hc : Fs.MachineCrash st st') :
    ∃ st'', Fs.OsCrash st st'' ∧ etcdCQ st st'' :=
  ⟨Fs.Tests.durCrash st st', Fs.Tests.durCrash_machine hok hc, bbolt.boltCrashWhole_durCrash _,
    w1_durCrash _ st st'⟩

/-- **The environment assumptions of etcd's deployments**, on each step of an execution (their
statements' `RobustWithAssumption etcdEnvAssumption`, over each extension's own semantics:
`etcdNetExtsReal`, `etcdFsExtsReal`; since 2026-12-04, #50): no file operation returns an I/O error
where it could succeed (`NoIoErr allIo`), no `flock`, `mmap` or `munmap` fails (`NoMapLockErr allIo`),
both on every file and path (`etcdSQ`); **no file reaches ext4's largest file size** (`NoFileMax allIo`,
2026-12-05, Upamanyu's choice (a) on #50, 7436803699: a `pwrite` never starts at or past `maxBytes`,
16 TiB, and an `ftruncate` or `fallocate` never targets past it, on any file, the WAL's and bbolt's among
them: an execution in which a file reaches that size is covered up to the step that would fail there
with `EFBIG`, not after); and every crash keeps a validating meta page of bbolt's `db` files whole and
the WAL's accepted frames as of one moment (`etcdCQ`: `bbolt.BoltCrashDb`, `WalFs.W1 walCodec`). Until
then the statements were over the file extension's semantics restricted by `etcdSQ` and `etcdCQ`
(`etcdFsSem`), now a proof device (`etcdstart/EnvTransfer.lean`). -/
abbrev etcdEnvAssumption [GooseExts] [GooseSemantics] [GoGlobalContext] [ElemExt Fs.fsExt] :
    Robustness.Assumption :=
  Fs.EnvAssumption (Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)) etcdCQ

/-- **The file extension's semantics the proofs are over** (a proof device, `etcdstart/EnvTransfer.lean`;
2026-12-06, `notes/wal-hdl-room.md` step 2): its steps restricted by all of `etcdEnvAssumption`'s conditions
on steps (`etcdSQ` and `NoFileMax allIo`), its crashes by `etcdCQ`, with the proof-only stall where they leave
a call no step (`Fs.fsSemStall`, `GooseLang/Ext/Fs/Stall.lean`). Until then `Fs.fsSemWithS etcdSQ etcdCQ`
(`etcdFsSem`; C★, 2026-11-29, the crashes; S3e the steps; before, the extension's own). -/
@[reducible] def etcdFsSemStall : ExtSemantics Fs.fsExt :=
  Fs.fsSemStall (Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)) etcdCQ

/-- Their semantics: the request ids' issue record's, and the file extension's `etcdFsSemStall`. -/
@[reducible] def etcdFsExtsStall : GooseSemantics := ⟨(idIssue_semantics, etcdFsSemStall, reflect_semantics, clock_semantics, ⟨⟩)⟩

/-- The model's facts hold of the restricted semantics (`etcdSQ` keeps steps, `NoFileMax` constrains only
the calls that may stall). -/
theorem etcdFsSemOk : letI := etcdFsSemStall; Fs.FsSemOk :=
  Fs.fsSemStall_ok _ etcdCQ
    (Fs.stepKeepsNS_noFileMax etcdSQ allIo (Fs.noIoErr_noMapLockErr_keeps allIo allIo))

/-- Every step of the restricted semantics satisfies `etcdSQ` or is a stall. -/
theorem etcdFsSQSat : Fs.FsStepSat etcdSQ (S := etcdFsSemStall) :=
  letI := etcdFsSemStall
  haveI : Fs.FsStepSat (Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)) := Fs.fsSemStall_sat _ etcdCQ
  Fs.fsStepSat_and_left etcdSQ (Fs.NoFileMax allIo)

/-- The restricted semantics' file system does not fail (`backend.FsNoErrAll`, at `allIo`). -/
theorem etcdFsNoErr : letI := etcdFsSemStall; backend.FsNoErrAll := by
  letI := etcdFsSemStall
  haveI : Fs.FsStepSat etcdSQ := etcdFsSQSat
  exact ⟨⟨allIo, fun _ _ => trivial, fun _ => trivial,
    Fs.fsStepSat_and_left (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo),
    Fs.fsStepSat_and_right (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)⟩⟩

/-- Their ghost state: each extension's own. -/
@[reducible] def etcdFsExtsInterp : GooseInterp := ⟨(idIssue_interp, Fs.fs_interp, reflect_interp, clock_interp, ⟨⟩)⟩

/-- **The etcd examples' semantics, as their statements take it**: each extension's own (the request
ids' issue record's, the Linux file extension's, `Fs.fs_semantics`, reflection's), no step removed; the
statements cover the executions that satisfy `etcdEnvAssumption` (2026-12-04, #50). -/
@[reducible] def etcdFsExtsReal : GooseSemantics :=
  ⟨(idIssue_semantics, Fs.fs_semantics, reflect_semantics, clock_semantics, ⟨⟩)⟩

set_option linter.defProp false in
/-- The statements' programs have the Linux file extension, at its own semantics (by computation). -/
@[reducible] def etcdFsExtsReal_hasFs :
    letI := etcdFsExtsReal; letI := etcdFsExtsInterp; letI : ExtSemantics Fs.fsExt := Fs.fs_semantics; HasExt Fs.fsExt :=
  letI := etcdFsExtsReal; letI := etcdFsExtsInterp; letI : ExtSemantics Fs.fsExt := Fs.fs_semantics
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The statements' programs have the issue record (by computation). -/
@[reducible] def etcdFsExtsReal_hasIdIssue : letI := etcdFsExtsReal; letI := etcdFsExtsInterp; HasExt idIssueExt :=
  letI := etcdFsExtsReal; letI := etcdFsExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

set_option linter.defProp false in
/-- The statements' programs have the clock extension (by computation). -/
@[reducible] def etcdFsExtsReal_hasClock : letI := etcdFsExtsReal; letI := etcdFsExtsInterp; HasExt clockExt :=
  letI := etcdFsExtsReal; letI := etcdFsExtsInterp
  { registered := rfl, sem_eq := rfl, interp_eq := rfl }

attribute [local instance] etcdFsExtsStall etcdFsExtsInterp etcdFsSemStall

/-- The programs have the issue record (by computation; a local instance of a closed theorem). -/
theorem etcdFsExts_hasIdIssue : HasExt idIssueExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- The programs have the Linux file extension (by computation; a local instance of a closed
theorem). -/
theorem etcdFsExts_hasFs : letI := etcdFsSemStall; HasExt Fs.fsExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- The programs have Go's reflection extension (`reflectExt`, stateless: it steps only on
`internal/reflectcore`'s primitive calls; by computation). -/
theorem etcdFsExts_hasReflect : HasExt reflectExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- The programs have the clock extension (`clockExt`, Perennial's: the machines' monotonic
clocks, which `time.now` reads; by computation). -/
theorem etcdFsExts_hasClock : HasExt clockExt where
  registered := rfl
  sem_eq := rfl
  interp_eq := rfl

/-- Every step of the restricted semantics has no I/O error (`etcdSQ`'s first half: what the WAL's
no-error specs use). -/
theorem etcdFsExts_sat : Fs.FsStepSat (Fs.NoIoErr allIo) (S := etcdFsSemStall) :=
  letI := etcdFsSemStall
  haveI : Fs.FsStepSat etcdSQ := etcdFsSQSat
  Fs.fsStepSat_and_left (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)

/-- Every step of the restricted semantics has no lock or mapping error (`etcdSQ`'s second half: what the
WAL's area carries for `cut`'s lock, `WalA.satL`; wal-fsfix2). -/
theorem etcdFsExts_satL : Fs.FsStepSat (Fs.NoMapLockErr allIo) (S := etcdFsSemStall) :=
  letI := etcdFsSemStall
  haveI : Fs.FsStepSat etcdSQ := etcdFsSQSat
  Fs.fsStepSat_and_right (Fs.NoIoErr allIo) (Fs.NoMapLockErr allIo)

/-- Every step of the restricted semantics leaves no file at ext4's largest file size (`NoFileMax allIo`,
the environment assumption's second half: what the WAL's area carries for its writers, `WalA.satM`;
wal-hdl-room step 3). -/
theorem etcdFsExts_satM : Fs.FsStepSat (Fs.NoFileMax allIo) (S := etcdFsSemStall) :=
  letI := etcdFsSemStall
  haveI : Fs.FsStepSat (Fs.StepAssumption.and etcdSQ (Fs.NoFileMax allIo)) := Fs.fsSemStall_sat _ etcdCQ
  Fs.fsStepSat_and_right etcdSQ (Fs.NoFileMax allIo)

attribute [local instance] etcdFsExts_hasFs etcdFsSemOk etcdFsExts_hasReflect etcdFsExts_hasClock

section start
variable [GoGlobalContext] {GF : BundledGFunctors}

/-- The local start resources of `[idIssueExt, fsExt]`: the file extension's (`osStart`). -/
theorem etcdFsExts_localStart [L : GooseLocalGS GF] (w : ExtsLocalState etcdFsExts.exts) :
    extsLocalStart (GF := GF) w ⊢ Fs.osStart (Fs.gooseOsGS (L := L)) (extLocal Fs.fsExt w) :=
  (sep_elim_right (P := iprop(True))).trans (sep_elim_left.trans sep_elim_right)

/-- **The start resources of the file extension** (`fs_start` for `[idIssueExt, fsExt]`): the
invariant of the mapped cells, every file, and the tree's shared view (`osShared`), nothing logged. -/
theorem etcdFs_start [hG : HeapGS .hasLC GF] (σ : state) (h : Fs.FsInit (extLocal Fs.fsExt σ.world)) :
    ⊢ extsLocalStart (GF := GF) σ.world ={⊤}=∗
      Fs.osInv (L := hG.goose_localGS) ∗
      ([∗map] i ↦ f ∈ (extLocal Fs.fsExt σ.world).fs.files, Fs.osFileStart (L := hG.goose_localGS) i f) ∗
      Fs.osShared (L := hG.goose_localGS) (extLocal Fs.fsExt σ.world).fs.roots
        ((extLocal Fs.fsExt σ.world).fs.treeDur, []) := by
  have Hl := etcdFsExts_localStart (GF := GF) (L := hG.goose_localGS) σ.world
  have hdisk : ∀ i f, (extLocal Fs.fsExt σ.world).fs.files !! i = some f →
      ∃ vs sz, f = Fs.OsFile.ofDisk vs sz := fun i f hf =>
    let ⟨img, sz, _, e⟩ := (h.2.2.2.2.2.2.1 i f hf).2; ⟨img, sz, e⟩
  iintro Hs
  icases Hl $$ Hs with Hs
  unfold Fs.osStart Fs.osStartF Fs.treeStart Fs.bytesMap Fs.metaMap
  icases Hs with ⟨⟨Hb, Hm, Hv⟩, Hd⟩
  ihave Hfs := Fs.start_files (Fs.gooseOsGS (L := hG.goose_localGS)) hdisk $$ [Hb Hm]
  · iframe
  imod Fs.osInv_alloc (L := hG.goose_localGS) ⊤ $$ Hv with #Hinv
  imod Fs.osSwitchKit_open (L := hG.goose_localGS) _ _ ⊤ $$ Hd with Hsh
  imodintro
  iframe Hinv Hsh
  iapply BigSepM.bigSepM_mono (fun {i f} _ =>
    (Fs.fileStart_eq (L := hG.goose_localGS) i f).1) $$ Hfs

end start

end EtcdGrove
end Perennial
