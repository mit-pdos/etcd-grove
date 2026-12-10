/- Lean-first (no Rocq counterpart).

**The intermediate states of a plain first start over a first start's leftovers** (#85 route A, 2026-12-10): the
resources `bootLeft.fs.law` (`BootLeftLaws.lean`) quantifies, made concrete, indexed by `bootLeft.Ix`: the WAL area
`a` of `wal.bootResLeftD` (`memberAreasLeft`) and which of its three cases the leftovers are (`bootLeft.LCase`: (A)
`walAreaFreshA`, (B) `walAreaBlankA`, (C) `walAreaUnnamedA`), so that the WAL side and the data side, separated by
`TouchDirAll(cfg.MemberDir())`, agree on it (case (B), a named blank WAL, is the one whose backend file may hold any
data, `dbLeft … true`). Go at the etcd fork pin (`server/etcdserver/bootstrap.go:53-130`, `etc/goose.py`):

* after `TouchDirAll(MemberDir())` (`:68`): the WAL side as it was (`bootLeft.sFw`) and the data directory with the
  member directory present (made if absent), its probe `.touch` gone (`bootLeft.dataMemA`, `bootLeft.sFsn`);
* after `bootstrapSnapshot` (`:72`): the claim on the backend's name `member/snap/db`, its file a first start's leftover
  (`bootLeft.dbSideF`, `bootLeft.sFx0`), at the WAL area's instances;
* after `wal.Exist`'s `true` (`:77`): the area's fresh pieces (`walAreaFreshAK`), the crash token, a blank WAL clean at
  its incarnation (`bootLeft.walBlankV`), and the backend file's side (`bootLeft.sFt`); `Unsaved` changes nothing
  (`sFu = sFt`); after `removeBackendDurably` the backend's name free (`bootLeft.sFv`);
* `Unsaved`'s `(false, nil)` and error arms are not reachable: `Fh = Fe = False` (`unsaved.go:36-94`: the blank WAL's
  one segment holds `Create`'s three records then zeros, read to `io.EOF`; `wal.Unsaved.spec`'s clean arm, the file
  system failing on no path, `bootFs.fsCtx.law`);
* the open's input (`bootLeft.sFx`, at `Option backend.Data`): `some D`, the backend's name holding a first start's
  pre-image `D` (`backend.fileHolds`, `bkPreImage D`: none, the empty database, the meta bucket alone); `none`, an
  interrupted bbolt `init`'s leftover (`bootLeft.dbInitAt`, A4's law).

The two calls whose laws are left open over these states (`bootLeft.touchMS.law`, `bootLeft.snapS.law`) are stated
here too, with the environment premise `bootFs.fsCtx.law` (the program's file-extension instances: the area's are
them, `bootFs.theFs_area`). Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsMemberLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **Which of `memberAreasLeft`'s cases the leftovers are**: (A) the WAL area fresh, (B) a blank WAL, (C) a blank WAL
whose name may not be durable, (D) (F12 (D1), 2026-12-10) a named blank WAL whose files may hold a torn first `Save`
(`walAreaTornA`). -/
inductive bootLeft.LCase
  | fresh
  | blank
  | unnamed
  | tornD

/-- The data side's `blank` flag of a case (`dataAreaLeftA`'s: only (B) and (D) have any backend data). -/
def bootLeft.LCase.isBlank : bootLeft.LCase → Bool
  | .blank => true
  | .tornD => true
  | _ => false

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The index of the intermediate states**: the WAL area and the leftovers' case. -/
abbrev bootLeft.Ix (GF : BundledGFunctors) := WalA GF × bootLeft.LCase

/-- **The WAL area `a` in the case `c`** (`memberAreasLeft`'s WAL conjunct). -/
def bootLeft.walSideC (c : bootLeft.LCase) (a : WalA GF) (dir : GoString) : IProp GF :=
  match c with
  | .fresh => walAreaFreshA a dir
  | .blank => walAreaBlankA a dir
  | .unnamed => walAreaUnnamedA a dir
  | .tornD => walAreaTornA a dir

/-- **A blank WAL clean at its incarnation**: the view of the WAL directory at incarnation `i`, a WAL with the empty
history, nothing cut or purged, and the incarnation's clean token (what `wal.Unsaved.spec`'s `(true, nil)` arm takes). -/
def bootLeft.walBlankV (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDirIsI a.dir i (some d) ∗ ⌜d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗
    WalFs.walCleanI a.dir i)

/-- **The WAL directory's view in any case**: no WAL, or a clean blank one (`bootLeft.walBlankV`'s). -/
def bootLeft.walViewL (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI a.dir i o ∗
    (⌜o = none⌝ ∨ ∃ d, ⌜o = some d ∧ d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i))

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The data directory `d` after `TouchDirAll(d/member)`** (at the instances in scope, the WAL area's roots `R`):
`dataAreaLeftA`'s body with the member directory present (`jm`, its whole claim held) and its probe `.touch` naming
nothing; `member/snap` absent only before `wal.Create` (`blank = false`), else a directory with `snapLeft`. -/
def bootLeft.dataMemF (R : Fs.Roots) (r d : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (jd : Fs.Ino) (h : Fs.NamesH) (jm : Fs.Ino) (hm : Fs.NamesH),
    ⌜(d, jd) ∈ R ∧ d ≠ r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ namesIn h [go!".touch", go!"member"] ∧
      h.cur !! go!"member" = some (.dir jm) ∧ namesIn hm [go!".touch", go!"snap"] ∧
      hm.cur !! go!".touch" = none⌝ ∗
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) jd ∗
    Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h ∗ touchLeft h ∗
    Fs.osNames jm (.except []) (DFrac.own 1) hm ∗
    (⌜hm.cur !! go!"snap" = none ∧ blank = false⌝ ∨
     ∃ (js : Fs.Ino) (hs : Fs.NamesH), ⌜hm.cur !! go!"snap" = some (.dir js)⌝ ∗
       Fs.osNames js (.except []) (DFrac.own 1) hs ∗ snapLeft js hs blank))

/-- **The backend's name `sd/db` as a first start leaves it** (at the instances in scope): the snapshot directory
`sd`'s spine and a share of its call permission, the whole claim on `db`, naming nothing or a file holding a first
start's leftover (`dbLeft`). -/
def bootLeft.dbSideF (sd : GoString) (blank : Bool) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dq : DFrac) (j : Fs.Ino) (qc : Qp) (h : Fs.NamesH),
    Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osPathS R sd dq j ∗ Fs.osCallPerm (Fs.callKey R sd) qc ∗
    Fs.osNames j (.only [go!"db"]) (DFrac.own 1) h ∗
    (⌜h.cur !! go!"db" = none⌝ ∨ ∃ i, ⌜h.cur !! go!"db" = some (.file i)⌝ ∗ dbLeft i blank))

end inst

/-- `dataMemF` at the WAL area's instances and roots. -/
def bootLeft.dataMemA (a : WalA GF) (d : GoString) (blank : Bool) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has
  bootLeft.dataMemF a.R a.r d blank

/-- **After `TouchDirAll(MemberDir())`, the WAL side**: the WAL directory the member's, the data directory a root of
the area's roots other than its own root, the WAL area as it was. -/
def bootLeft.sFw (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗
    ⌜∃ jd, (cfg.DataDir', jd) ∈ p.1.R ∧ cfg.DataDir' ≠ p.1.r⌝ ∗
    bootLeft.walSideC p.2 p.1 (srvWalDirOf cfg.DataDir'))

/-- **After `TouchDirAll(MemberDir())`, the snapshot's input**: the data directory with its member directory. -/
def bootLeft.sFsn (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  bootLeft.dataMemA p.1 cfg.DataDir' p.2.isBlank

/-- **After `bootstrapSnapshot`, the backend file's side**, at the WAL area's instances. -/
def bootLeft.sFx0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  letI := p.1.ext; letI := p.1.semOk; letI := p.1.has
  bootLeft.dbSideF (config.snapDirOf cfg.DataDir') p.2.isBlank

/-- The WAL area's fresh pieces, the crash token, and the configuration's pure facts. -/
def bootLeft.walRest (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝ ∗
    walAreaFreshAK a (srvWalDirOf cfg.DataDir') ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walCrashTok))

/-- **After `wal.Exist`'s `true`** (and after `Unsaved`'s `(true, nil)`): the area's rest, a clean blank WAL, the
backend file's side. -/
def bootLeft.sFt (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  iprop(bootLeft.walRest cfg p.1 ∗ bootLeft.walBlankV p.1 ∗ bootLeft.sFx0 cfg p)

/-- **After `removeBackendDurably`**: the area's rest, the clean blank WAL, the backend's name free (at the area's
instances). -/
def bootLeft.sFv (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  iprop(bootLeft.walRest cfg p.1 ∗ bootLeft.walBlankV p.1 ∗
    (letI := p.1.ext; letI := p.1.semOk; letI := p.1.has; backend.fileFreeF (config.backendPathOf cfg.DataDir')))

/-- (F12 (D1), case (D)) **The WAL side of case (D) through the blank-WAL branch**: the configuration's pure facts
and the area holding the named blank WAL whose files may be torn (`walAreaTornA`), kept whole: `wal.Exist` answers
`true` on it and gives it back, `wal.Unsaved`'s `(true, nil)` arm gives it back (`wal.Unsaved.wp_tornA2`), and
`removeBackendDurably` leaves it alone. -/
def bootLeft.walTornR (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) : IProp GF :=
  iprop(⌜cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝ ∗ ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝ ∗
    walAreaTornA a (srvWalDirOf cfg.DataDir'))

/-- (case (D)) **After `removeBackendDurably`**: the torn area, the backend's name free. -/
def bootLeft.sFvD (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) : IProp GF :=
  iprop(bootLeft.walTornR cfg a ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; backend.fileFreeF (config.backendPathOf cfg.DataDir')))

/-- **After `removeBackendDurably`, in every case**: `bootLeft.sFv` in (A), (B), (C), `sFvD` in (D). -/
def bootLeft.sFvL (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) : IProp GF :=
  match p.2 with
  | .fresh => bootLeft.sFv cfg p
  | .blank => bootLeft.sFv cfg p
  | .unnamed => bootLeft.sFv cfg p
  | .tornD => bootLeft.sFvD cfg p.1

/-- **The open's input** (`bootstrapBackend(cfg, false)`'s): a first start's pre-image `D` at the backend's name
(`some D`), or an interrupted bbolt `init`'s leftover (`none`, `bootLeft.dbInitAt`: A4's law). -/
def bootLeft.sFx (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Option backend.Data → IProp GF
  | some D => iprop(backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗ ⌜bkImage.bkPreImage D⌝)
  | none => bootLeft.dbInitAt (config.backendPathOf cfg.DataDir')

end defs

section residual
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **OPEN LAW: `TouchDirAll(lg, cfg.MemberDir())` on the leftovers** (`bootLeft.touchM.law` at the states above),
given the program's file-extension instances. True of Go (`client/pkg/fileutil/fileutil.go:49-85`): `member` absent
(cases (A), (C) before `Create`'s `MkdirAll` of it) is made (`MkdirAll`, the parent synced) and probed, empty;
present, its mode checked, the parent synced, `member/.touch` written (truncating a leftover probe) and removed. The
WAL area is untouched. To be proved from `fileutil.TouchDirAll.spec`: its `.absent` arm as
`bootFs.touchMember_law_holds` (`BootFsMemberLaws.lean`), its `.dir` arm as `bootLeft.touchData_area`
(`BootLeftLawsProof.lean`), at `member` in place of the data directory. -/
abbrev bootLeft.touchMS.law : Prop :=
  bootFs.fsCtx.law (GF := GF) → ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster),
  bootLeft.touchM.law cfg (wal.bootResLeftD (GF := GF) cfg cl) (bootLeft.sFw cfg) (bootLeft.sFsn cfg)

/-- **OPEN LAW: `bootstrapSnapshot(cfg)` on the data directory with its member directory** (`bootLeft.snap.law` at
the states above), given the program's file-extension instances: the plain rows `bootOk` needs and the backend's
name `member/snap/db` with its leftover (`bootLeft.sFx0`). True of Go (`bootstrap.go:214-257`): `TouchDirAll` makes
`member/snap` or probes the existing one (a leftover `.touch` truncated and removed), the three `RemoveMatchFile`s
remove nothing (its names are `.touch` and `db`), `snap.New` returns the snapshotter. To be proved from
`bootstrapSnapshot.spec`'s `.lent` mode (`sn = none` or the found `(js, hs)`) and a carve of the snapshot directory's
names that leaves `db` aside (`bootSnap.snapDir_carve` asks every name of `snap.snapDirNames` absent, `db` among
them, where a leftover `db` may name a file). -/
abbrev bootLeft.snapS.law : Prop :=
  bootFs.fsCtx.law (GF := GF) → ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF),
  cfg.DataDir'.length < 2 ^ 60 → Fs.DirFits cfg.DataDir' →
  bootLeft.snap.law cfg (bootLeft.sFsn cfg p) (bootLeft.sFx0 cfg p)

end residual

section split
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The data side of a case** (`memberAreasLeft`'s data conjunct): `dataAreaLeftA a d c.isBlank` in (A), (B), (C);
in (D) (F12 (D1) dfix) `bootLeft.dataAreaLeftAD a d cl`, `db` absent or a well-formed database at the cluster `cl`. -/
def bootLeft.dataSideC (cl : Cluster) (c : bootLeft.LCase) (a : WalA GF) (d : GoString) : IProp GF :=
  match c with
  | .fresh => dataAreaLeftA a d false
  | .blank => dataAreaLeftA a d true
  | .unnamed => dataAreaLeftA a d false
  | .tornD => bootLeft.dataAreaLeftAD a d cl

/-- A case's data side is `dataAreaLeftA` at its `blank` flag (in (D), `dataAreaLeftAD_left`). -/
theorem bootLeft.dataSideC_left (cl : Cluster) (c : bootLeft.LCase) (a : WalA GF) (d : GoString) :
    bootLeft.dataSideC (GF := GF) cl c a d ⊢ dataAreaLeftA a d c.isBlank := by
  cases c
  · exact .rfl
  · exact .rfl
  · exact .rfl
  · exact bootLeft.dataAreaLeftAD_left a d cl

/-- **`memberAreasLeft` at one area and case** (the case split the leftover laws go through, so that a new case of
`memberAreasLeft` changes `bootLeft.LCase`, `walSideC`, `dataSideC` and these lemmas only; #84 7590751740, F12 D1's
(D)). -/
theorem memberAreasLeft_splitD (cl : Cluster) (d : GoString) :
    memberAreasLeft (GF := GF) cl d ⊢
      ∃ (a : WalA GF) (c : bootLeft.LCase), bootLeft.walSideC c a (srvWalDirOf d) ∗ bootLeft.dataSideC cl c a d := by
  unfold memberAreasLeft
  iintro ⟨%a, H⟩
  icases H with (H | H | H | H)
  · iexists a, bootLeft.LCase.fresh
    simp only [bootLeft.walSideC, bootLeft.dataSideC]
    iexact H
  · iexists a, bootLeft.LCase.blank
    simp only [bootLeft.walSideC, bootLeft.dataSideC]
    iexact H
  · iexists a, bootLeft.LCase.unnamed
    simp only [bootLeft.walSideC, bootLeft.dataSideC]
    iexact H
  · iexists a, bootLeft.LCase.tornD
    simp only [bootLeft.walSideC, bootLeft.dataSideC]
    iexact H

/-- `memberAreasLeft_splitD` with the data side as `dataAreaLeftA` (in (D), less `dbWF`). -/
theorem memberAreasLeft_split (cl : Cluster) (d : GoString) :
    memberAreasLeft (GF := GF) cl d ⊢
      ∃ (a : WalA GF) (c : bootLeft.LCase), bootLeft.walSideC c a (srvWalDirOf d) ∗ dataAreaLeftA a d c.isBlank := by
  refine (memberAreasLeft_splitD cl d).trans ?_
  iintro ⟨%a, %c, Hw, Hd⟩
  iexists a, c
  iframe Hw
  iapply bootLeft.dataSideC_left $$ Hd

/-- The converse of `memberAreasLeft_splitD`, at one area and case. -/
theorem memberAreasLeft_join (cl : Cluster) (a : WalA GF) (c : bootLeft.LCase) (d : GoString) :
    bootLeft.walSideC c a (srvWalDirOf d) ∗ bootLeft.dataSideC cl c a d ⊢ memberAreasLeft (GF := GF) cl d := by
  unfold memberAreasLeft
  cases c <;> simp only [bootLeft.walSideC, bootLeft.dataSideC] <;> iintro H <;> iexists a
  · ileft; iexact H
  · iright; ileft; iexact H
  · iright; iright; ileft; iexact H
  · iright; iright; iright; iexact H

end split

end EtcdGrove
end Perennial
