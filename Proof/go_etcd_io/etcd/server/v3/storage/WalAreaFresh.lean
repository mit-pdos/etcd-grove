/-
**A fresh WAL area: what a member's first start hands the WAL** (wal-link P2, 2026-11-19;
`notes/wal-link-scope.md` §3.4 P2, §6). Lean-first.

`walAreaFresh dir`: the area `a` (`WalA`: the file system's instances, the WAL ghost state, the I/O
set, the roots, the area `a.r` and its directory `a.jr`) whose WAL directory is `dir` (`r/wal`), with
what `wal.Create(lg, dir, md)` takes of the area (`Spec/.../storage/wal/Create.lean`): the area's
invariants (`walAreaOk`, at the server's marshaller `walSrvMr`), the area durable (`dirDurable`), its
spine, the program's part of it (`walAreaRes`), the whole call permission of its root, the generation's
free lock token, the generation's crash token (`walCrashTok`; T1, 2026-12-02, approved by coordinator-E for
Upamanyu on #50: the area's own allocation makes it, `walBoot0`, and the WAL `Create` opens over the area hands it
on in `wal.bootOk`, for the crash-aware keep `srvWalKeep`; until then dropped at the allocation), and no WAL in
`dir` (`walAbsent`, from which `Create`'s update from the view `none`);
and the facts on the paths `Create` takes (`InArea`, `cleanAbsPath`; not `Create`'s bound on the
directory's length, `dir.length < 2 ^ 59`, which holds of every path Linux accepts and which a faithful
`bootstrap` checks, or fails, itself). (wal-fsfix2, 2026-11-20) The area `a` also carries the no-lock-error
instance (`a.satL`, `NoMapLockErr a.Sio`) and `Fs.DirFits dir` (`a.fits`; from the member's name of at most 200
bytes at the allocation, `dirFits_srvWalDirOf_memberDataDir`), and every path below its directory in `a.Sio` by path
(`a.covP`; the closed theorems' `allIo` covers every path), and (2026-11-23, claim #34) the WAL directory itself in `a.Sio`
by path (what `wal.Exist`'s `ReadDir` opens). So a faithful `bootstrap`, given it, can call `Create` and build
the open WAL `wal.bootOk` gives. The closed
theorems allocate it once per member, at adequacy (`lib/etcdstart/WalAreas.lean`), from the per-member
`fsExt` root (`walAreaOf`) their premise `etcdWalAreasInit` says is present and holds no WAL name.

`dataAreaFresh d` (2026-11-19, approved by the user via etcd-grove-03: `notes/datadir-relative-unsat.md`):
the member's data directory `d`, a root of its own (absolute, `memberDataDir`), empty, with the whole of it in
the tree's shared mode: its spine, the whole call permission of its root, and the whole claim on its names,
none of which names an entry. What a faithful `bootstrap` makes the backend's and the snapshots' files of
(`bootOk`'s `Hpath`, `Hsfree`: their claims are in this root's tree, `config.backendPathOf d`). Allocated with
the WAL area (`etcdWalAreasInit`). (2026-11-23, claim #34, approved by the owner via the coordinator) Also the
dispenser of the call permission above the roots (`Fs.osAboveInv`, persistent, the mode switch's): `bootstrap`'s
`TouchDirAll(DataDir)` syncs the root's parent, above the roots (`TouchDirAll.spec` (`.dir`)); and `d` shorter
than `PATH_MAX` (4096 bytes: `IsDirWriteable`'s `filepath.Join` bound; the members' `memberDataDir`s are, by
their WAL directories' `Fs.DirFits`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayout

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The fresh WAL area `a`, whose WAL directory is `dir`** (see the file header; (B'), 2026-12-02, approved
provisionally by coordinator-E for Upamanyu on #50: T1's text at a named area, so that `wal.Create.specSrv` can return
the area it opened, `h.toWalA = a`). -/
def walAreaFreshA (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗ WalFs.walCrashTok ∗
      WalFs.walAbsent a.dir)))

/-- `walAreaFreshA`'s pure facts, the area kept ((B'), 2026-12-02). -/
theorem walAreaFreshA_facts (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊢ ⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
      a.Sio.path a.dir⌝ ∗ walAreaFreshA a dir := by
  iintro Ha
  iunfold walAreaFreshA at Ha
  icases Ha with ⟨%hp, Hr⟩
  isplitr
  · ipureintro; exact hp
  iunfold walAreaFreshA
  iframe Hr
  ipureintro; exact hp

/-- **The fresh WAL area `a` without its crash token and disk fragment** (hNS H7, N6: `wal.Create.specSrv`'s pre, whose
client keeps `WalFs.walCrashTok` and `WalFs.walAbsent a.dir` itself; `walAreaFreshA`'s other rows). -/
def walAreaFreshAK (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaRes a.jr ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- `walAreaFreshA` is `walAreaFreshAK` with the crash token and the disk fragment (hNS H7, N6). -/
theorem walAreaFreshA_iffK (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊣⊢ walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walCrashTok ∗ WalFs.walAbsent a.dir)) := by
  unfold walAreaFreshA walAreaFreshAK
  constructor
  · iintro ⟨%hp, Ho, Hd, Hp, Hr, Hc, Hu, Hk, Ha⟩
    iframe Ho Hd Hp Hr Hc Hu Hk Ha
    ipureintro; exact hp
  · iintro ⟨⟨%hp, Ho, Hd, Hp, Hr, Hc, Hu⟩, Hk, Ha⟩
    iframe Ho Hd Hp Hr Hc Hu Hk Ha
    ipureintro; exact hp

/-- **A fresh WAL area whose WAL directory is `dir`** (see the file header): `walAreaFreshA` at some area
(definitionally T1's text). -/
def walAreaFresh (dir : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, walAreaFreshA a dir)

/-- **A fresh data directory `d`, a root of its own, wholly the caller's** (see the file header), at some
file-extension instances (the program's, `extsLocalStart`'s). -/
def dataAreaFresh (d : GoString) : IProp GF :=
  iprop(∃ (S : ExtSemantics Fs.fsExt) (ok : Fs.FsSemOk (S := S)) (has : HasExt Fs.fsExt) (R : Fs.Roots)
      (j : Fs.Ino) (h : Fs.NamesH),
    ⌜cleanAbsPath d ∧ d.length < 4096 ∧ ∀ b, h.cur !! b = none⌝ ∗
    (letI := S; letI := ok; letI := has
     iprop(Fs.osInv ∗ Fs.osSharedInv R ∗ Fs.osAboveInv ∗ Fs.osPathS R d (DFrac.own 1) j ∗
      Fs.osCallPerm (Fs.callKey R d) 1 ∗ Fs.osNames j (.except []) (DFrac.own 1) h)))

/-- **A member's fresh areas** (2026-11-19): its WAL area `a`, whose WAL directory is `srvWalDirOf d`
(`walAreaFreshA`), and its data directory `d` fresh (`dataAreaFresh`'s body) at the WAL area's file-extension
instances and roots, a root `(d, jd)` of `a.R` other than the WAL area's root `a.r`. ((B), 2026-12-02, approved by
coordinator-E for Upamanyu on #50, with (B'): until then the two areas at instances and roots of their own,
`walAreaFresh (srvWalDirOf d) ∗ dataAreaFresh d`, so that nothing tied the data directory to the WAL's roots, which
the crash-aware keep row `srvKeepRow` states of the server's WAL, `(dd, jd) ∈ h.R ∧ h.r ≠ dd`. The adequacy
allocates both areas over one `osSharedInv R`, `lib/etcdstart/WalAreas.lean`.) -/
def memberAreasFresh (d : GoString) : IProp GF :=
  iprop(∃ a : WalA GF, walAreaFreshA a (srvWalDirOf d) ∗ ∃ (jd : Fs.Ino) (h : Fs.NamesH),
    ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ ∀ b, h.cur !! b = none⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osInv ∗ Fs.osSharedInv a.R ∗ Fs.osAboveInv ∗ Fs.osPathS a.R d (DFrac.own 1) jd ∗
      Fs.osCallPerm (Fs.callKey a.R d) 1 ∗ Fs.osNames jd (.except []) (DFrac.own 1) h)))

/-- The member's WAL directory is its area's `wal`. -/
theorem srvWalDirOf_inArea (dd : GoString) : WalFs.InArea (walAreaOf dd) (srvWalDirOf dd) go!"wal" :=
  ⟨by unfold walNameOk; decide, by simp [srvWalDirOf, List.append_assoc]⟩

/-- **The WAL area's pure facts** (S5, 2026-12-03, A1): the WAL directory `wal` in the area's root, the root a clean
absolute path, the directory's path within the file system's bounds: what the restart's callees
(`bootstrapBackend`'s restart arm, `wal.Exist`/`Unsaved`, `bootstrapWALFromSnapshot`) take as premises, and what the
first start's `walAreaFresh` states. -/
def walAreaFacts (a : WalA GF) : Prop :=
  WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ Fs.PathFits a.dir

/-- **The area's share a restart holds beside its files** (see the file header). Its last conjunct, the area's pure
facts (`walAreaFacts`), added by S5 (2026-12-03, A1): the restart's callees take them; a producer has them from the
area's creation (`walAreaFresh`). -/
def walAreaHeld (a : WalA GF) (qp : Qp) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
    WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half ∗ ⌜walAreaFacts a⌝)

/-- **The area's pure facts, from its share** (kept). -/
theorem walAreaHeld_facts (a : WalA GF) (qp : Qp) :
    walAreaHeld a qp ⊢ walAreaHeld a qp ∗ ⌜walAreaFacts a⌝ := by
  unfold walAreaHeld
  iintro ⟨#Hao, Hpath, Hres, Hcp, %h⟩
  isplitl [Hpath Hres Hcp]
  · isplitr
    · iexact Hao
    isplitl [Hpath]
    · iexact Hpath
    isplitl [Hres]
    · iexact Hres
    isplitl [Hcp]
    · iexact Hcp
    ipureintro; exact h
  · ipureintro; exact h


/-- (AR-10 graceful rows, 2026-12-03) **The area's persistent part, out of a fresh area** (kept). -/
theorem walAreaFreshA_ok (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊢
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(□ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r)) ∗ walAreaFreshA a dir := by
  iintro Ha
  iunfold walAreaFreshA at Ha
  icases Ha with ⟨%hp, #Hao, Hr⟩
  iframe Hao
  iunfold walAreaFreshA
  iframe Hr Hao
  ipureintro; exact hp

/-- (AR-10 graceful rows, 2026-12-03) **The area's share from its pieces**: the persistent `walAreaOk`, the root's
path claim, reservation and half call permission (what `wal.Create.specSrv` gives back), and the area's
`InArea`/`cleanAbsPath` (`walAreaFreshA`'s); its `PathFits` is the area's `fits`. -/
theorem walAreaHeld_intro (a : WalA GF) (qp : Qp) (hia : WalFs.InArea a.r a.dir go!"wal")
    (hca : cleanAbsPath a.r) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(□ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗
       WalFs.walAreaRes a.jr ∗ Fs.osCallPerm (Fs.callKey a.R a.r) (1 : Qp).half)) ⊢
      walAreaHeld a qp := by
  iintro ⟨#Hao, Hp, Hr, Hc⟩
  unfold walAreaHeld
  iframe Hao Hp Hr Hc
  ipureintro
  exact ⟨hia, hca, ⟨by have := a.fits.1; omega, a.fits.2⟩⟩

end defs

end EtcdGrove
end Perennial
