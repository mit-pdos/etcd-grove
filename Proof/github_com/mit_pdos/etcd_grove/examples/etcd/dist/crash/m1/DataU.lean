/- Lean-first (no Rocq counterpart).

**Milestone 1, the boot-stage data store (row D1's body; etcd-grove-d4 hSC, 2026-12-11).** The realization of
`skel/Specs/BootOps.lean`'s `DataUI` (`FDU`): `isDataStoreU`, `dataInvU`, `backendU`, `snapU`, `openCertU`, `M`.

It is `Robust.dataBodyAt`'s `first`/`opened`/`moved` arms (`robust/DataRep.lean`) with the overlay removed (no lifecycle
`dataFresh`/`γf`, `dataFirstLife`, `freshTie`; no floor, take tokens or live-take registry; no payload pair `γdb`, tie
constants `γdt`, retirement `dataLive`, client record `DataCl`; no birth/pending/window marks `γbn`/`γpn`/`γwt`; no
born arms). What is kept, at the generation's names `g : DataGU` (`DataUBase.lean`), through `g.toG` (the old
`DataG` at `g`'s names, every overlay name `0`, so that the old row predicates are reused verbatim):
* the first start's rows (`dataDirs`: the claims on `dd` and `member`, half of the row state `γdr`), the `db` row
  before the open (`dataDbFirst`: the crash-aware file, half of the backend file's one-shot `γk`, the view `γv`), the
  snapshot directory's pin (`dataSnapsB`, `γps`), the open's record (`dataDbOpened`, pinned in the registry `γpr`),
  the moved arm (the durable spine, `dataDbNameV`, the commit invariant's pin in `γpk`, `γk` shot), and
  `dataFirstLeft`'s spine arm (a crashed first start's `member/snap`, `dataFirstLeftU`);
* the handles' registry (`dataHU`): the snapshot directory's invariant at images and removals `False` (no `.snap.db`
  is on disk or received in milestone 1: `clImgU`'s docstring, `DataURest.lean`), the open records' and the commit
  invariants' registries at the staged payload `KBp` (D3-16).

The representation holds the skeleton's `dataAbsU γd ½ d` (shape S2: frozen at the open), every backend `d` holds a
boot stage (I-F at `w = none`/unsaved, `DECISIONS.md` item 3), no image and no rename (`d.snaps = ∅`, `d.ren = none`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURest
public import Spec.os.Remove
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (DataPh DataView DataO dataDirs dataDbFirst dataDbOpened dataSnapsB dataView
  dataDbNameV dataBkOpen dataPinK dataPin dataPinNone dataReg pinSlot dataRowC dataSnapDbIdleH dataFirstTie
  dataGoneTie dataMkDur dataDbTie dataN dataHN)

/-! ## The old names at `g` -/

/-- **`g` as the old generation record** (`Robust.DataG`): the kept names at `g`'s, every overlay name `0` (no predicate
of this file reads them). -/
abbrev DataGU.toG (g : DataGU) : Robust.DataG where
  γps := g.γps
  γpr := g.γpr
  γpk := g.γpk
  γk := g.γk
  γdb := 0
  γa := 0
  γv := g.γv
  γdr := g.γdr
  γbn := 0
  γpn := 0
  γwt := 0
  γtk := 0
  γfo := 0
  γfic := 0
  γfout := 0
  γdt := 0
  γrt := 0
  γlt := 0
  γq := g.γcq

/-- The abstract state's backend part (the old `DataAbs`, which the old ties read). -/
abbrev DA.toAbs [GooseExts] (d : DA) : Robust.DataAbs := ⟨d.db, d.pend⟩

/-! ## The handles -/

section handles
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The snapshot directory's invariant at the token `γk`** (I-S), at the network's image certificate `img` (the
realization's, the member's `γn.N.img`) and the removal facts `snapRmM g.γrm` (the lead's decision 2026-12-11: no
`.snap.db` is removed before Start, `ReleaseSnapDBs` runs only on the server's run, `server.go:1123, :2164`; the body
keeps half of the counter's authority at 0, `dataRestU`, so a crash refutes every removal fact). -/
def snapHandleU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) : IProp GF :=
  iprop(∃ γl γh : GName, inv (snapDirNh γh) (snapDirInvK (config.snapDirOf c.dd) c.γsd γk γl γh img (snapRmM g.γrm)) ∗
    -- (row 6b-2, 2026-12-19) the keep's crash reader of the defragmentation names' home (`snapDirKeepR`)
    □ (snapDirOpen γl -∗ snapCrash.tmpAccess hG.goose_localGS (config.snapDirOf c.dd)))

instance snapHandleU_persistent (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γk : GName) :
    Persistent (snapHandleU (GF := GF) c img g γk) := by
  unfold snapHandleU; infer_instance

/-- **The crash-mode open's record at `(i0, D)`, its token `γo`** (`bkRecAt`), at the staged payload `KBp γpf` (I-B,
I-F; D3-16: `Finalize`'s one-shot `γpf`). -/
def recHandleU (γpf : GName) (x : Ino × backend.Data × GName × DataO) : IProp GF :=
  iprop(∃ (KB : backend.Data → backend.Data → IProp GF) (IC : backend.Data → backend.Data → IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName) (P : BParams) (W Pk : BNames → IProp GF),
      ⌜KB = KBp γpf⌝ ∗ bkRecAt x.1 x.2.1 KB IC Out gic gout x.2.2.1 x.2.2.2.γq P W Pk)

instance recHandleU_persistent (γpf : GName) (x : Ino × backend.Data × GName × DataO) :
    Persistent (recHandleU (GF := GF) γpf x) := by
  unfold recHandleU; infer_instance

/-- **The backend's commit invariant at `(γt, i0)`** (`cmtInvKc`), at the staged payload `KBp γpf` (I-B, I-F;
D3-16). -/
def bkHandleU (γpf : GName) (x : GName × Ino × DataO) : IProp GF :=
  iprop(∃ (γb : BNames) (P : BParams) (W Pk : IProp GF) (IC : backend.Data → backend.Data → IProp GF)
      (Out : backend.Data → IProp GF) (gic gout : GName), cmtInvKc γb P W Pk (KBp γpf) IC Out gic gout x.1 ∗
      -- (#92 landing 2b-2 stage 1) the opener's quarter parked at the record's file, against the open's exchange
      -- token (`mfU`'s `gq := g.γcq`, the pinned open's `γq`)
      backend.inoPark γb.db x.2.1 x.2.2.γq)

instance bkHandleU_persistent (γpf : GName) (x : GName × Ino × DataO) : Persistent (bkHandleU (GF := GF) γpf x) := by
  unfold bkHandleU; infer_instance

/-- **The handles' registry** (P4; `Robust.dataHB` at `g`, the payload `KBp g.γpf`): the snapshot directory's pinned
handle, and the registries of the open records and of the commit invariants. -/
def dataHBU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(pinSlot g.γps (snapHandleU c img g) ∗ dataReg g.γpr (recHandleU g.γpf) ∗ dataReg g.γpk (bkHandleU g.γpf))

/-- **The store's persistent handle** (`Robust.dataH`): the file system's generation invariants (F-D4-4: `osInv`,
the dispenser above the roots `osAboveInv`, `TouchDirAll.spec`'s and `bootstrapSnapshot.specAt`'s pre), its shared invariant, the registry, and the open's
mode's saved certificate and output, and (D4, the data helper's request 2026-12-11) the file system's configuration
(`theFs GF = some _`: `backend.onFs` and `FsNoErrAll` for `bootstrapSnapshot`'s steps) (`mfU g`'s `γgic`/`γgout` at `ICp`/`Outp`, what the open's commit invariant reads,
`cmtInvKc`). -/
def dataHU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(osInv ∗ osAboveInv ∗ osSharedInv g.R ∗ inv dataHN (dataHBU c img g) ∗
    savedPredOwn g.γgic DFrac.discard (fun p : backend.Data × backend.Data => ICp (GF := GF) g.γpf p.1 p.2) ∗
    savedPredOwn g.γgout DFrac.discard (Outp (GF := GF) g.γpf) ∗ ⌜∃ cx, theFs GF = some cx⌝)

instance dataHU_persistent (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : Persistent (dataHU (GF := GF) c img g) := by
  unfold dataHU; infer_instance

end handles

/-! ## The body -/

section body
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **A claim's names settled below the commit bound `n`**: a crash keeping every entry below `n` leaves each name as
it is now (`namesSettled` at a bound: `namesSettled_below`). -/
def settledBelowU (js : Ino) (hs : NamesH) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) → ∀ b, hs.valAfter js K b = hs.cur !! b

/-- **Every crash of the claim `h` on `j` leaves its probe `.touch` absent or a file** (`touchP` at every `valAfter`):
stable under a `.touch`-only step that writes a file or removes it (`IsDirWriteable`,
`client/pkg/fileutil/fileutil.go:36-45`). -/
def touchAllU (j : Ino) (h : NamesH) : Prop := ∀ K : Nat → Prop, touchP (h.valAfter j K)


/-- **The spine arm's row state** (D2 finding 12): the row state `γdr` names the claim on `member/snap/db` at its
history `hs`, halves in the body (`dataFirstLeftU`) and code (`dataCodeFSU`), so that `removeBackendDurably`'s unlink
agrees the two halves of that claim without the shared mode's invariant. (F-D4-10, the data lead's decision
2026-12-11, option (1)) It also names the member and data directories' claims off the spine, `jm` at `hm` and `jd` at
`hd` (code's and the body's halves, `TouchDirAll`'s `.dir` steps over the spine arm, `client/pkg/fileutil/fileutil.go:49-62`,
agree the two halves' histories through it, as the first arm's lenders do through its row). The first two components
are as before (D2 reads `.1`, `.2.1`). (D3-20, the data lead's decision 2026-12-11) The fourth component is the data
`Dd` the spine's `db` file holds at rest (I-F; as the `dataDirs` arm's row data, `dataFirstTie`): `bootstrapBackend`'s
open fixes the data it opens at before the call (`bootstrap.go:322-326`, `bbolt.Open` reads the file), so code's half
pins it; `removeBackendDurably`'s commit (`bootstrap.go:304-314`) moves it to `∅`. -/
def spineRowU [GooseExts] (js : Ino) (hs : NamesH) (jm : Ino) (hm : NamesH) (jd : Ino) (hd : NamesH)
    (Dd : backend.Data) : Ino × DirCl × DataSub × backend.Data := (js, .whole hs, some (jm, .whole hm, some (jd, hd)), Dd)

theorem settledBelowU_of (js : Ino) (hs : NamesH) (n : Nat) (h : namesSettled js hs) : settledBelowU js hs n :=
  fun K _ b => h K b

/-- **`first` at a data directory a crashed first start left with `member/snap` made** (`Robust.dataFirstLeft` without
the overlay; `dataIdleFresh`'s third arm, booted by `dataBootF_snapLeft`'s port): the durable spine, half of the claim
on `db` (code holds the other half, `dataCodeFSU`: `bootstrapSnapshot` at the restart mode splits it so, D4b) and its
file at rest, half of the row state `γdr` at the spine row (`spineRowU js hs`, code holds the other half: D2
finding 12), `γk`'s and the view's halves, and the snapshot directory's pin set. (D2) The rows are at a body-internal
state `a` (as `first`'s other disjunct) and the claim's history `hs` settled below the commit bound `n`, in two
states: at rest (`hs = hs0`), or in `removeBackendDurably`'s window (the unlink logged on `hs0`, `rmOutHo`'s shape;
the removal pending in `a`, a crash may restore the file `hs0` names), the file's rows at `hs0`. (F-D4-3, 2026-12-11,
the data helper's choice (a)) Half of the data and member directories' claims off the spine (code holds the other
halves and the probes, `dataCodeFSU`; `TouchDirAll` runs at code's half with this one lent), at histories whose every
crash leaves `.touch` absent or a file (`touchAllU`), the member directory tied to the spine (`osSpineDur jm [snap]
js`, and (F-D4-9) `osSpineDur jd [member] jm`: the directory `TouchDirAll(cfg.MemberDir())`'s path names,
`bootstrap.go:68`; nothing in `Fs` gives a directory a unique parent): what the crash reads the probes' kinds from. The
row state (`spineRowU`, F-D4-10) names both claims' histories. The view is at `.run false`, which marks a first start over a crashed
first start's spine in milestone 1 (no other arm of milestone 1 uses that phase; `dataView_agree` refutes the dataDirs
arm against it). (D3-19, the data lead's decision (a) 2026-12-11) The file at rest is `dataSnapDbIdleHU` (its blank
arm a settled non-empty image, what the crash-mode `Open` takes, `bootstrap.go:326`). (D3-20) At rest the file's data
is the row state's `Dd` (`a.db.getD ∅ = Dd`), which code's half of `γdr` pins across `bootstrapBackend`'s call. -/
def dataFirstLeftU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : IProp GF :=
  iprop(∃ (blank : Bool) (jd js : Ino) (hs : NamesH) (a : Robust.DataAbs) (n : Nat) (hs0 : NamesH) (Dd : backend.Data),
    ⌜(a = d.toAbs ∨ (d.pend = none ∧ a = ⟨d.db, some ∅⟩)) ∧ (c.dd, jd) ∈ g.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧
      c.dd.length < 4096 ∧ settledBelowU js hs0 n⌝ ∗ osCommitLb n ∗
    (⌜hs = hs0 ∧ a.pend = none ∧ a.db.getD ∅ = Dd⌝ ∗ ghostVar g.γwin ((1 : Qp).half) false ∨
     ⌜(∃ (i : Ino) (x s : Nat), hs = hs0.log x (rmFileEnt js go!"db" i s)
        (restrictN (.only [go!"db"]) (GMap.delete go!"db" hs0.cur))) ∧ settledBelowU js hs0 n ∧ a.pend = some ∅⌝ ∗
     ghostVar g.γwin ((1 : Qp).half) true) ∗
    osSpineDur jd [go!"member", go!"snap"] js ∗ osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
    dataSnapDbIdleHU hs0 blank a.db ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ (∃ J i0 : Ino, dataView g.toG (.run false, J, i0)) ∗
    dataSnapsB (c.toN g.R) g.toG true ∗
    (∃ (jm : Ino) (hd hm : NamesH), ⌜touchAllU jd hd ∧ touchAllU jm hm ∧ dataLeftNamesU jd jm hd hm⌝ ∗ osSpineDur jd [go!"member"] jm ∗
      osSpineDur jm [go!"snap"] js ∗
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
      osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd)))

/-- **The snapshot directory's saved-indices map before the directory is made** (I-S; `Robust.dataUnbornIn`'s second
part, which the member invariant held in the old design): its authority, empty, until `TouchDirAll(SnapDir)` allocates
the directory's invariant from it (route (A)); nothing after. Given back at a crash (`dataIdleFresh`'s arms 1-2). -/
def dataSnapAuthU (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub) : IProp GF :=
  if Robust.DataSub.snapMade ms then iprop(True) else ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit)

instance dataSnapAuthU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (ms : DataSub) : Timeless (dataSnapAuthU (GF := GF) c img ms) := by
  unfold dataSnapAuthU; split <;> infer_instance

end body

/-! ## `bootstrapSnapshot`'s window (F-D4-5) -/

/-- (F-D4-5, the old design's window, `robust/DataRep.lean` on `d4-hsc-integ`) **`dbTie` over the crashes keeping the
window's `mkdir`** (the log index `x` of `member/snap`'s `mkdir`, `bootstrap.go:69` → `snap.New`'s `TouchDirAll`,
`client/pkg/fileutil/fileutil.go:57-62`): until `bootstrapSnapshot` returns, the commit bound `n` may not cover `x`, and
a crash dropping `x` reads `db` in no directory of the row, so the tie is needed only at `K x`. -/
def dbTieXU (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (s : CState) : Prop :=
  ∀ K : Nat → Prop, K x → (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
    ∀ i, hs.valAfter js K go!"db" = some (.file i) → sIno s = some i

section dbkeepX
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF] [L : GooseLocalGS GF]

/-- (F-D4-5) **`dbKeepFS` at the window's tie `dbTieXU x`** (the window's `db` row, `dataDbFirstFU`). -/
def dbKeepFSXU (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) : IProp GF :=
  iprop(∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
    ⌜dbTieXU x js hs n s⌝ ∗
    ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ Robust.dbIdleS (L := L) blank D s)

/-- (F-D4-5) The window's row read at a crash keeping `x` and the claim's entries below `n`, naming the file `i`: the
settled row's form (`Robust.dbKeepF`) at a tie that holds at that crash, so `Robust.dbKeepF_crashD` reads it. -/
theorem dbKeepFSXU_at (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (K : Nat → Prop)
    (hKx : K x) :
    dbKeepFSXU (L := L) x js hs n blank D ⊢
      ∃ (γk : GName) (s : CState), ghostVar γk (1 : Qp).half s ∗ invResS (L := L) s ∗ dbStOk (L := L) blank s ∗
        ⌜(∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) → ∀ i, hs.valAfter js K go!"db" = some (.file i) →
          sIno s = some i⌝ ∗
        ghostVar γk (1 : Qp).half s ∗ thrResS (L := L) s ∗ ⌜CsWf s⌝ ∗ Robust.dbIdleS (L := L) blank D s := by
  unfold dbKeepFSXU
  iintro ⟨%γk, %s, Hv1, Hi, Hok, %ht, Hrest⟩
  iexists γk, s
  iframe Hv1 Hi Hok Hrest
  ipureintro; exact ht K hKx

end dbkeepX

/-- (F-D4-5) **A crash finding `member/snap` at the row's `js` kept its `mkdir`** (logged at `x`): at every crash
keeping the claims' entries below `n`, `jm`'s `snap` naming `js` forces `K x`. -/
def dataWinKU [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n x : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    ∀ jm cm js hs, ms = some (jm, cm, some (js, hs)) → cd.val jd K go!"member" = some (.dir jm) →
      cm.val jm K go!"snap" = some (.dir js) → K x

/-- (F-D4-5) **The snapshot directory's names as every crash keeping the committed entries finds them**: once a crash
keeps `member/snap` at `js`, it names only `.touch` (nothing or a file) and `db` (what the window's crash rebuilds the
directory raw from). -/
def dataWinHU [GooseExts] (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) →
    ∀ jm cm js hs, ms = some (jm, cm, some (js, hs)) → cd.val jd K go!"member" = some (.dir jm) →
      cm.val jm K go!"snap" = some (.dir js) →
      (∀ b, (hs.valAfter js K b).isSome → b ∈ [go!".touch", go!"db"]) ∧ touchP (hs.valAfter js K)

section window
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (F-D4-5) **The body's half of the claims below `jd` at the window flag `w`**: outside the window route (A)'s
(`dataSubRowA`: on `js` only `db`); in it (`member/snap` made, its invariant not yet allocated), half of `js`'s whole
claim (`dataSubClaims`). -/
def dataSubRowFU (w : Bool) (ms : DataSub) : IProp GF :=
  if w then iprop(⌜Robust.DataSub.snapMade ms = true⌝ ∗ dataSubClaims (1 : Qp).half ms)
  else Robust.dataSubRowA false (1 : Qp).half (1 : Qp).half ms

/-- (F-D4-5) **`dataDirs` at `first` with the window**: `dataDirs … false` out of it (`dataDirsFU_false`); in it, the
body's half of `js`'s whole claim and its crash shape (`dataWinHU`). -/
def dataDirsFU (c : Robust.DataN) (g : Robust.DataG) (w blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat)
    (Dd : backend.Data) : IProp GF :=
  iprop(⌜(c.dd, jd) ∈ c.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
      Robust.dataLeftHA jd cd ms n blank ∧ (w = true → dataWinHU jd cd ms n)⌝ ∗
    cd.own jd (1 : Qp).half ∗ dataSubRowFU w ms ∗ osCommitLb n ∗ ghostVar g.γdr (1 : Qp).half (jd, cd, ms, Dd) ∗
    ⌜Robust.dataMsTie jd cd ms⌝)

theorem dataDirsFU_false (c : Robust.DataN) (g : Robust.DataG) (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub)
    (n : Nat) (Dd : backend.Data) :
    dataDirsFU (GF := GF) c g false blank jd cd ms n Dd ⊣⊢ dataDirs c g false blank jd cd ms n Dd := by
  unfold dataDirsFU dataDirs dataSubRowFU
  simp only [Bool.false_eq_true, ↓reduceIte, false_implies, and_true]
  exact .rfl

/-- (F-D4-5) **The `db` row at the window flag `w`**: `dataDbFirst` out of the window; in it, at the `mkdir`'s index
`x` (`dataWinKU`), the row's tie only at crashes keeping `x` (`dbKeepFSXU`). -/
def dataDbFirstFU (w : Bool) (c : Robust.DataN) (g : Robust.DataG) (blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) : IProp GF :=
  match w, ms with
  | false, _ => dataDbFirst c g blank ms n Dd
  | true, some (_, _, some (js, hs)) =>
      iprop(∃ x : Nat, ⌜dataWinKU jd cd ms n x⌝ ∗
        dbKeepFSXU (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n blank Dd ∗
        dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗ ∃ J i0 : Ino, dataView g (.first, J, i0))
  | true, _ => dataDbFirst c g blank ms n Dd

theorem dataDbFirstFU_false (c : Robust.DataN) (g : Robust.DataG) (blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) :
    dataDbFirstFU (GF := GF) false c g blank jd cd ms n Dd = dataDbFirst c g blank ms n Dd := rfl

/-- (F-D4-5) **A quarter of the unset pin** (`γps`, no new name): in the window the body holds one, code's probe token
on `js` the other (the D4 sub-helper's lends). -/
def dataPinQU (γp : GName) : IProp GF := dghostVar γp (DFrac.own ((1 : Qp).half).half) (none : Option GName)

theorem dataPinQU_pinned (γp γk : GName) : dataPin (GF := GF) γp γk ∗ dataPinQU γp ⊢ False := by
  unfold dataPin dataPinQU
  iintro ⟨Hp, Hn⟩
  icases dghostVar_agree γp _ _ _ _ $$ Hp Hn with %he
  cases he

theorem dataPinQU_join (γp : GName) : dataPinQU (GF := GF) γp ∗ dataPinQU γp ⊢ dataPinNone GName γp := by
  unfold dataPinQU dataPinNone
  iintro ⟨H1, H2⟩
  icombine H1 H2 as H
  rw [← Qp.half_add_half ((1 : Qp).half)]
  iexact H

/-- (F-D4-5) **The snapshot directory's pin at the window flag**: `dataSnapsB` out of the window; in it, a quarter of
the unset pin. -/
def dataSnapsWU (c : Robust.DataN) (g : Robust.DataG) (w made : Bool) : IProp GF :=
  if w then dataPinQU g.γps else dataSnapsB c g made

/-- (F-D4-5) **The snapshot map's authority at the window flag**: in the window the invariant is not yet allocated, so
the body holds the authority (`bootstrapSnapshot`'s return allocates the invariant from it); out of it,
`dataSnapAuthU`. -/
def dataSnapAuthWU (c : DataNU) (img : w64 → backend.Data → IProp GF) (w : Bool) (ms : DataSub) : IProp GF :=
  if w then ghostMapAuth c.γsd 1 (∅ : GMap w64 Unit) else dataSnapAuthU c img ms

instance dataSnapAuthWU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (w : Bool) (ms : DataSub) :
    Timeless (dataSnapAuthWU (GF := GF) c img w ms) := by
  unfold dataSnapAuthWU; split <;> infer_instance

instance dbKeepFSXU_timelessR (x : Nat) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) :
    Timeless (dbKeepFSXU (G := hG.goose_globalGS) (L := hG.goose_localGS) x js hs n blank D) := by
  unfold dbKeepFSXU; infer_instance

instance dataSubRowFU_timeless (w : Bool) (ms : DataSub) : Timeless (dataSubRowFU (GF := GF) w ms) := by
  unfold dataSubRowFU
  cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · infer_instance
  · rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataSubClaims, DirCl.own] <;> infer_instance

instance dataDirsFU_timeless (c : Robust.DataN) (g : Robust.DataG) (w blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) : Timeless (dataDirsFU (GF := GF) c g w blank jd cd ms n Dd) := by
  unfold dataDirsFU DirCl.own; infer_instance

instance dataDbFirstFU_timeless (w : Bool) (c : Robust.DataN) (g : Robust.DataG) (blank : Bool) (jd : Ino) (cd : DirCl)
    (ms : DataSub) (n : Nat) (Dd : backend.Data) : Timeless (dataDbFirstFU (GF := GF) w c g blank jd cd ms n Dd) := by
  rcases w with _ | _ <;> rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp only [dataDbFirstFU] <;> infer_instance

instance dataSnapsWU_timeless (c : Robust.DataN) (g : Robust.DataG) (w made : Bool) :
    Timeless (dataSnapsWU (GF := GF) c g w made) := by
  unfold dataSnapsWU dataPinQU; cases w <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> infer_instance

end window

section body2
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (D3-9, the data lead's decision 2026-12-11, revised after SPINE's STOP) **`removeBackendDurably`'s window, shared
with code**: a flag `g.γwin` (halves: the body's here, code's in `dataCodePreU`/`dataCodePreUM` at `false` between
calls), `true` from the unlink's commit (`rmLend`) to the client's commit (`closeRm`/`finalU`); outside it the body's
internal state `a` is the abstract one. Code holding `isDataStoreU` (its half at `false`) refutes the window by
agreement: in Go `removeBackendDurably` returns only after its fsync (`bootstrap.go:304-314`), and no other call sees the
window. (A pure key on code's row state cannot do this: the row is the same inside the window and after it.) -/
def dataWinU (g : DataGU) (d : DA) (a : Robust.DataAbs) : IProp GF :=
  iprop(∃ w : Bool, ghostVar g.γwin ((1 : Qp).half) w ∗ ⌜w = false → a = d.toAbs⌝)

instance dataWinU_timeless (g : DataGU) (d : DA) (a : Robust.DataAbs) : Timeless (dataWinU (GF := GF) g d a) := by
  unfold dataWinU; infer_instance

/-- **The body at the abstract state `d`, in the sub-state `ph`** (`Robust.dataBodyAt`'s pre-birth arms without the
overlay; see the file header). In `first` the old ties are at a body-internal state `a`: the abstract state, or
(D2) `removeBackendDurably`'s window from its unlink to the client's commit, where the abstract `d` is unchanged and the
removal (`∅`) is pending in `a`. In `opened` and `moved`, `d` is the state at the open (S2): the backend's commits move
only the payload `KBp`, in the record or the commit invariant (the handles). The born sub-states do not occur in
milestone 1 (`False`). -/
def dataBodyU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : DataPh → IProp GF
  | .first => iprop((∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (a : Robust.DataAbs) (w : Bool),
      ⌜(a = d.toAbs ∨ (d.pend = none ∧ a = ⟨d.db, some ∅⟩)) ∧ dataFirstTie a Dd ∧ dataGoneTie jd cd ms n a ∧
        (w = false → Robust.DataSub.snapMade ms = true → dataMkDur jd cd ms n)⌝ ∗
      dataDirsFU (c.toN g.R) g.toG w blank jd cd ms n Dd ∗ dataDbFirstFU w (c.toN g.R) g.toG blank jd cd ms n Dd ∗
      dataSnapsWU (c.toN g.R) g.toG w (Robust.DataSub.snapMade ms) ∗ dataSnapAuthWU c img w ms ∗
      dataWinU g d a) ∨
      dataFirstLeftU c img g d)
  | .opened => iprop((∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (i0 : Ino) (Dl Dc : backend.Data),
      ⌜dataDbTie d.toAbs Dl Dc ∧ dataGoneTie jd cd ms n d.toAbs ∧ dataMkDur jd cd ms n⌝ ∗
      dataDirs (c.toN g.R) g.toG false blank jd cd ms n Dd ∗
      dataDbOpened (c.toN g.R) g.toG ms n i0 Dd ∗ token g.γcq ∗ dataSnapsB (c.toN g.R) g.toG true) ∨
    -- (D3-17, the data lead's decision 2026-12-11) the open over a crashed first start's spine (`dataFirstLeftU`'s
    -- claims, the file lent to the record): a first start crashed after `bootstrapSnapshot` (bootstrap.go:69) leaves
    -- `member/snap` durable and no WAL (:118), so the next first start opens over the spine (:101); the spine's
    -- `.only` claims are discarded, so `dataDirs` cannot hold them
    (∃ (jd jm js : Ino) (hd hm hs : NamesH) (n : Nat) (i0 : Ino) (D Dl Dc : backend.Data),
      ⌜dataDbTie d.toAbs Dl Dc ∧ (c.dd, jd) ∈ g.R ∧ c.dd ≠ c.rw ∧ cleanAbsPath c.dd ∧ c.dd.length < 4096 ∧
        touchAllU jd hd ∧ touchAllU jm hm ∧ dataLeftNamesU jd jm hd hm⌝ ∗ osCommitLb n ∗
      osSpineDur jd [go!"member", go!"snap"] js ∗ osSpineDur jd [go!"member"] jm ∗ osSpineDur jm [go!"snap"] js ∗
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
      osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗
      ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd D) ∗
      dataDbOpened (c.toN g.R) g.toG (some (jm, .whole hm, some (js, hs))) n i0 D ∗ token g.γcq ∗
      dataSnapsB (c.toN g.R) g.toG true))
  | .moved => iprop(∃ (blank : Bool) (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : backend.Data)
        (J i0 : Ino) (Dl Dc : backend.Data),
      ⌜dataDbTie d.toAbs Dl Dc⌝ ∗ dataDirs (c.toN g.R) g.toG true blank jd cd ms n Dd ∗
      osSpineDur jd [go!"member", go!"snap"] J ∗ dataDbNameV g.toG .moved J i0 ∗ dataBkOpen g.toG g.toG.o i0 ∗ token g.γcq ∗
      dghostVar g.γk DFrac.discard (some i0) ∗ dataSnapsB (c.toN g.R) g.toG true)
  | _ => iprop(False)

/-- **The store's facts on the abstract state** (I-B, I-F; S2): every backend it holds is a boot stage; no received
image, no rename. -/
def dataAbsOkU [GooseExts] (d : DA) : Prop :=
  (∀ D, d.dbOut D → bootStageB D) ∧ d.snaps = ∅ ∧ d.ren = .none ∧ d.prov = .none

/-- **The representation without the abstract state's half** (what an `os` step's resources rebuild, `dataStoreU_nest`),
with half of the snapshot removal counter's authority at 0 (I-S: no `.snap.db` is removed before Start; code holds the
other half until the handover, `dataCodePreU`, `dataCodePostU`). -/
def dataRestU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : IProp GF :=
  iprop(⌜dataAbsOkU d⌝ ∗ monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ∃ ph : DataPh, dataBodyU c img g d ph)

/-- **The store's representation** (private): the abstract state's half at `γd` (the client holds the other, split
between the member invariant's and the boot thread's quarters) and the rest at that state. -/
def dataRepU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) : IProp GF :=
  iprop(∃ d : DA, dataAbsU γd (1 : Qp).half d ∗ dataRestU c img g d)

/-! ### Timelessness -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dataFirstLeftU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) :
    Timeless (dataFirstLeftU (GF := GF) c img g d) := by
  haveI := fun made => Robust.dataSnapsB_timeless (GF := GF) (c.toN g.R) g.toG made
  haveI := fun j cs j' => Robust.osSpineDur_timeless (GF := GF) j cs j'
  haveI := fun hs blank o => Robust.dataSnapDbIdleH_timeless (GF := GF) hs blank o
  unfold dataFirstLeftU; infer_instance

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 1000000 in
instance dataBodyU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) (ph : DataPh) :
    Timeless (dataBodyU (GF := GF) c img g d ph) := by
  haveI := fun ms n i0 D => Robust.dataDbOpened_timeless (GF := GF) (c.toN g.R) g.toG ms n i0 D
  haveI := fun o i0 => Robust.dataBkOpen_timeless (GF := GF) g.toG o i0
  haveI := fun ph J i0 => Robust.dataDbNameV_timeless (GF := GF) g.toG ph J i0
  haveI := fun made => Robust.dataSnapsB_timeless (GF := GF) (c.toN g.R) g.toG made
  haveI := fun e blank jd cd ms n Dd => Robust.dataDirs_timeless (GF := GF) (c.toN g.R) g.toG e blank jd cd ms n Dd
  haveI := fun j cs j' => Robust.osSpineDur_timeless (GF := GF) j cs j'
  haveI := fun blank ms n Dd => Robust.dataDbFirst_timeless (GF := GF) (c.toN g.R) g.toG blank ms n Dd
  haveI := dataFirstLeftU_timeless (GF := GF) c img g d
  haveI := fun ms => dataSnapAuthU_timeless (GF := GF) c img ms
  haveI := fun w blank jd cd ms n Dd => dataDirsFU_timeless (GF := GF) (c.toN g.R) g.toG w blank jd cd ms n Dd
  haveI := fun w blank jd cd ms n Dd => dataDbFirstFU_timeless (GF := GF) w (c.toN g.R) g.toG blank jd cd ms n Dd
  haveI := fun w made => dataSnapsWU_timeless (GF := GF) (c.toN g.R) g.toG w made
  haveI := fun w ms => dataSnapAuthWU_timeless (GF := GF) c img w ms
  rcases ph with _ | _ | _ | _ | _ | _ | _ <;> simp only [dataBodyU] <;> infer_instance

instance dataRestU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (d : DA) : Timeless (dataRestU (GF := GF) c img g d) := by
  unfold dataRestU; infer_instance

instance dataRepU_timeless (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) : Timeless (dataRepU (GF := GF) c img g γd) := by
  unfold dataRepU; infer_instance

end body2

/-! ## Code's side and the store -/

section store
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- (D2, 2026-12-11) **Every write of the snapshot directory's claim but `.touch`'s is below the commit bound `nc`**: as `dataJsTouchOnly` (`SrvKeep.lean:237`), with `removeBackendDurably`'s unlink of the backend
file (`bootstrap.go:304`, `rmFileEnt`) admitted once durable (its entry below `nc`, which code's `osCommitLb nc`
witnesses: the call returns after the directory's fsync, `bootstrap.go:314`), so that a body in the removal's window
is never left behind by a returned call (D2 finding 11). (D4 F-D4-8, 2026-12-11) Its `mkdir` (`bootstrapSnapshot`'s,
`bootstrap.go:243`, a write of every name of the new directory, `MetaOp.Writes`) and `removeBackendDurably`'s unlink are
such writes; `.lent`'s post bounds the former (C1 (a)). -/
def dataJsTouchOrRmBelow (x : Ino × DirCl × DataSub × backend.Data) (nc : Nat) : Prop :=
  ∀ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH), x.2.2.1 = some (jm, cm, some (js, hs)) →
    ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → xe.1 < nc

theorem dataJsTouchOrRmBelow_of (x : Ino × DirCl × DataSub × backend.Data) (nc : Nat) (h : dataJsTouchOnly x) :
    dataJsTouchOrRmBelow x nc :=
  fun jm cm js hs hx xe hxe b hb hw => (h jm cm js hs hx xe hxe b hb hw).elim

/-- (D2 finding 10) **Code's half of the claim on `member/snap/db`**, once the row names the snapshot directory (the
body's `dataSubRowA` holds the other half): what `removeBackendDurably` unlinks with (`q`) and lends the body's
half of (`r`). -/
def dataDbClaimCU (ms : DataSub) : IProp GF :=
  match ms with
  | some (_, _, some (js, hs)) => osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs
  | _ => iprop(emp)

theorem dataDbClaimCU_noSnap (ms : DataSub) (h : Robust.DataSub.snapMade ms = false) :
    ⊢ dataDbClaimCU (GF := GF) ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · exact .rfl
  · exact .rfl
  · simp [Robust.DataSub.snapMade] at h

/-- The member directory's leftover probe file (`dataCodeFxU`'s, F-D4-2), once the row names the directory. -/
def dataMTouchU (ms : DataSub) : IProp GF :=
  match ms with
  | some (jm, cm, _) => WalFs.tmpEnt (cm.val jm (fun _ => True) go!".touch")
  | none => iprop(emp)

/-- (F-D4-5, the data helper's decision with D4, 2026-12-11; the pin: coordinator's OK 2026-12-11) **Code's copy of the snapshot directory's opened invariant and of the store's pin with the handle it pins** (`snapHandleU`, the registry slot's: what `snapU` needs at `bootstrapSnapshot`'s return, where no later credit reads the registry; D4 task 4, 2026-12-11) once the row names `member/snap` (`snapDirInvL`, persistent; `snapDir_init` gives it at `TouchDirAll(SnapDir)`, `bootstrap.go:69`): `bootstrapSnapshot`'s `.restart` mode takes it (its pre is `snapDirPre ∨ snapDirInvL`) at a data directory a first start of this generation already pinned. The pin (`dataPin g.γps γk`, persistent, no new name) carries the developer fact that the snapshot directory made at this row is the one the store's pin names (set at `bootstrapSnapshot`'s return, after `TouchDirAll(SnapDir)` synced its parent, `client/pkg/fileutil/fileutil.go:57-62, :80-84`): it excludes `bootstrapSnapshot`'s window (`dataPinQU`) wherever code holds its side, and gives `snapU`'s pinned handle at a restart. `emp` before. -/
def dataSnapInvCU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub) : IProp GF :=
  if Robust.DataSub.snapMade ms then
    iprop(snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗ ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk)
  else iprop(emp)

theorem dataSnapInvCU_noSnap (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (ms : DataSub)
    (h : Robust.DataSub.snapMade ms = false) : ⊢ dataSnapInvCU (GF := GF) c img g ms := by
  unfold dataSnapInvCU; rw [h]; exact .rfl

/-- (option (a), 2026-12-11) **Code's call permission on the data directory**: whole before `member/snap` is made (`TouchDirAll`'s `.absent` arm needs it); some share after, `bootstrapSnapshot`'s return having put a share in the snapshot directory's invariant (`snap.snapDirOwn`). -/
def dataCallCU (g : DataGU) (c : DataNU) (ms : DataSub) : IProp GF :=
  if Robust.DataSub.snapMade ms then iprop(∃ q : Qp, osCallPerm (callKey g.R c.dd) q) else osCallPerm (callKey g.R c.dd) 1

/-- (option (a), 2026-12-11) **Code's claims at the row**: `dataRowC` before `member/snap` is made; after it, the `.except` halves of the data and member directories' claims split at `member`/`snap`, with `member/snap` in the durable spine (code's `.only` halves went to the snapshot directory's invariant and the spine at `bootstrapSnapshot`'s return, `bootstrap.go:69`, after `TouchDirAll`'s parent sync, `client/pkg/fileutil/fileutil.go:57-62`).
(D3-10/D3-12, 2026-12-11) And the two directories' probe name `.touch` naming nothing on those halves: `bootstrap` runs
`bootstrapSnapshot` only after `TouchDirAll(cfg.DataDir)` and `TouchDirAll(cfg.MemberDir())` returned `nil`
(`bootstrap.go:63-69`), each of whose `IsDirWriteable` removed the probe it wrote (`client/pkg/fileutil/fileutil.go:36-45`),
and nothing after them writes `.touch`; `bootstrapBackend` hands these halves to the server (`dataHalfKA`). -/
def dataRowCU (x : Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  match x with
  | (jd, cd, some (jm, cm, some (js, _)), _) => iprop(∃ (h1 hd h2 hm : NamesH),
      ⌜cd = DirCl.split go!"member" h1 hd ∧ cm = DirCl.split go!"snap" h2 hm ∧
        hd.cur !! go!".touch" = none ∧ hm.cur !! go!".touch" = none⌝ ∗
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
      osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗ osSpineDur jd [go!"member", go!"snap"] js)
  | _ => dataRowC x

/-- **Code's side at the row state `x`, at the whole call permission** (`Robust.dataCodeFx` without the abstract
state's half, which the client holds through `dataAbsU`): the view's half at `first`, the data directory's path and
its whole call permission, half of `γk` unshot, half of the row state and code's halves of the directories' claims
(`dataRowC`), the row's directories as the claims name them (`dataMsTie`), code's half of the claim on
`member/snap/db` once made (`dataDbClaimCU`), and the snapshot directory's claim logged only `.touch` or `db`'s unlink
below a commit bound code holds (`dataJsTouchOrRmBelow`, D2). (F-D4-2) And the leftover probe file `.touch` of the data and member directories, whole:
`IsDirWriteable` (`client/pkg/fileutil/fileutil.go:36-45`) writes `dir/.touch` and then removes it, so a crash between
the two leaves the file, which the next `TouchDirAll`'s probe takes (`TouchDirAll.spec`'s `.dir` arm, `WalFs.tmpEnt`;
the old `dataMTouch`, `robust/DataTouchM.lean:440`). -/
def dataCodeFxU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (x : Ino × DirCl × DataSub × backend.Data) : IProp GF :=
  iprop(∃ (jd J i0 : Ino), dataView g.toG (.first, J, i0) ∗ osPathS g.R c.dd (DFrac.own 1) jd ∗
    dataCallCU g c x.2.2.1 ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
    ⌜x.1 = jd ∧ Robust.dataMsTie x.1 x.2.1 x.2.2.1⌝ ∗ (∃ nc : Nat, osCommitLb nc ∗ ⌜dataJsTouchOrRmBelow x nc⌝) ∗
    ghostVar g.γdr (1 : Qp).half x ∗ dataRowCU x ∗ dataDbClaimCU x.2.2.1 ∗
    WalFs.tmpEnt (x.2.1.val x.1 (fun _ => True) go!".touch") ∗ dataMTouchU x.2.2.1 ∗
    dataSnapInvCU c img g x.2.2.1)

theorem dataCallCU_noSnap (g : DataGU) (c : DataNU) (ms : DataSub) (h : Robust.DataSub.snapMade ms = false) :
    dataCallCU (GF := GF) g c ms ⊣⊢ osCallPerm (callKey g.R c.dd) 1 := by
  unfold dataCallCU; rw [h]; simp only [Bool.false_eq_true, ↓reduceIte]; exact .rfl

theorem dataRowCU_noSnap (x : Ino × DirCl × DataSub × backend.Data) (h : Robust.DataSub.snapMade x.2.2.1 = false) :
    dataRowCU (GF := GF) x ⊣⊢ dataRowC x := by
  obtain ⟨jd, cd, ms, Dd⟩ := x
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩
  · exact .rfl
  · exact .rfl
  · simp [Robust.DataSub.snapMade] at h

/-- **Code's side at a boot from a `member/snap` a crashed first start left, at the probe state `T`** (`Robust.dataCodeFS`
without the abstract state's half). (F-D4-3, (E)) `TouchDirAll(dd)`, `TouchDirAll(member)` and `bootstrapSnapshot` run
over the existing directories (`bootstrap.go:63-69`): the data and member directories' claims off the spine (idle arm
3's, `robust/DataRep.lean:2727-2729`), code's half of the claim on `member/snap/db` (`dataFirstLeftU` holds the other).
(F-D4-3, choice (a)) Code holds half of the two directories' claims (`dataFirstLeftU` the other half), the view at
`.run false` (the spine marker, `dataFirstLeftU`), and (D2 finding 11) a commit bound past every unlink it logged on
`db` (`settledBelowU js hs nc`), so that a body in `removeBackendDurably`'s window at a call's entry stays closable.
(D4 task 4, 2026-12-11) And the store's pin with its handle (the spine arm's, registered at the alloc): `snapU` at
`bootstrapSnapshot`'s `.restart`, where no credit reads the registry. (D3-10/D3-12, 2026-12-11) `T hd hm` at the two
claims' histories: the snapshot directory's handle (its prefix `snapDirPre`, `snapDirRaw_alloc`'s, before
`bootstrapSnapshot`; its invariant `snapDirInvL` after) and the probe name `.touch` of the two directories, which the
handle of each stage records (`dataFSTouchU`, `dataFSTouchUD`, `dataFSTouchUM`). -/
def dataCodeFSUT (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (T : NamesH → NamesH → IProp GF) :
    IProp GF :=
  iprop(∃ (jd J i0 : Ino), dataView g.toG (.run false, J, i0) ∗ osPathS g.R c.dd (DFrac.own 1) jd ∗
    (∃ (jm js : Ino) (hd hm hs : NamesH) (Dd : backend.Data), osSpineDur jd [go!"member", go!"snap"] js ∗ osSpineDur jd [go!"member"] jm ∗
      osNames jd (.except [go!"member"]) (DFrac.own (1 : Qp).half) hd ∗
      osNames jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
      osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) hs ∗ ghostVar g.γdr (1 : Qp).half (spineRowU js hs jm hm jd hd Dd) ∗
      (∃ nc : Nat, osCommitLb nc ∗ ⌜settledBelowU js hs nc⌝) ∗ T hd hm) ∗
    (∃ q : Qp, osCallPerm (callKey g.R c.dd) q) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Ino) ∗
    (∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk))

/-- (D3-10/D3-12; bsnap, 2026-12-11) **The spine arm's probe state at `isDataStoreU`**: before `bootstrapSnapshot`
(the alloc's, and the two `TouchDirAll`s' pre; `isDataStoreU` comes only from `alloc`, `removeBackendDurably` returns
`isDataStoreUS`), the snapshot directory's prefix (`snapDirPre`, the crash image's: `bootstrapSnapshot`'s `.restart`
arm over the proved `bootstrapSnapDirClean.spec`) with the two directories' probe leftovers whole (`touchLeft`,
`IsDirWriteable`'s `.touch`, `client/pkg/fileutil/fileutil.go:36-45`: a crash between its write and its remove leaves
the file). The snapshot directory's invariant comes only after `bootstrapSnapshot` (`dataFSTouchUS`). -/
def dataFSTouchU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (hd hm : NamesH) : IProp GF :=
  iprop(snapDirPre (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) iprop(emp) ∗ touchLeft hd ∗ touchLeft hm)

/-- (D3-10/D3-12) **The spine arm's probe state after `TouchDirAll(cfg.DataDir)` returned `nil`** (`bootstrap.go:63`):
the snapshot directory's prefix; the data directory's `.touch` names nothing; the member directory's leftover whole. -/
def dataFSTouchUD (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (hd hm : NamesH) : IProp GF :=
  iprop(snapDirPre (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) iprop(emp) ∗ ⌜hd.cur !! go!".touch" = none⌝ ∗ touchLeft hm)

/-- (D3-10/D3-12) **The spine arm's probe state after `TouchDirAll(cfg.MemberDir())` returned `nil`**
(`bootstrap.go:67`): the snapshot directory's prefix; `.touch` names nothing in either directory. -/
def dataFSTouchUM (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (hd hm : NamesH) : IProp GF :=
  iprop(snapDirPre (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) iprop(emp) ∗
    ⌜hd.cur !! go!".touch" = none ∧ hm.cur !! go!".touch" = none⌝)

/-- **Code's side at a boot from a crashed first start's `member/snap`, at `isDataStoreU`** (`dataFSTouchU`). -/
def dataCodeFSU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  dataCodeFSUT c img g (dataFSTouchU c img g)

/-- (E1, the data helper's decision 2026-12-11) **The open backend's names `Finalize`'s stage records**: the open
token's names (`bOpen γ q` reads only `γ.opn`, `γ.cls`), so that `backendU`'s `Close` pieces and `finU`'s rows, split by
`Finalize`, name the same open token (`dataU.serverRows.law` joins them in `newPostKM … bootLeft`). -/
def bOpenNames (γ : backend.BNames) : GName × GName := (γ.opn, γ.cls)

theorem bOpen_of_names (γ γ' : backend.BNames) (q : Qp)
    (h : bOpenNames γ = bOpenNames γ') : backend.bOpen (GF := GF) γ q ⊣⊢ backend.bOpen γ' q := by
  unfold bOpenNames at h
  simp only [Prod.mk.injEq] at h
  unfold backend.bOpen
  rw [h.1, h.2]
  exact .rfl

/-- **Code's side before the backend's open** (`Robust.dataCodeF` without the abstract state's half): the row state's and
the claims' halves (served to both `TouchDirAll`s and `bootstrapSnapshot` in turn, `DataTouchM`'s lends), or the spine
arm, with `Finalize`'s stage whole (unset) and the commit invariant's crashed-side token `g.γct` (the open's mode
`mfU g` names it; the open puts it in the `moved` body's `dataBkOpen`). (bsnap, 2026-12-11) Before `bootstrapSnapshot`
only: the row does not name `member/snap` (`snapMade = false`), the spine arm holds the snapshot directory's prefix
(`dataFSTouchU`); `isDataStoreU` comes only from `alloc` (`removeBackendDurably` returns `isDataStoreUS`). -/
def dataCodePreU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(((∃ x : Ino × DirCl × DataSub × backend.Data, ⌜Robust.DataSub.snapMade x.2.2.1 = false⌝ ∗
      dataCodeFxU c img g x) ∨ dataCodeFSU c img g) ∗
    ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗ token g.γcq ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false)

/-- **Code's side after the backend's open** (C: `bootstrapBackend` returns `isDataStoreO` beside `backendU`, which
holds the open's pieces and the stage's other half): the backend file's one-shot shot at the open's inode and code's
half of `Finalize`'s stage `b` (`false` until `Finalize` takes the backend's rows into `finU`), and (B, the data helper's
decision 2026-12-11) the snapshot directory's open handle, code's copy of `dataSnapInvCU`'s (`snapDirOpen` included,
which the registry's `snapHandleU` lacks), for `dataU.serverRows.law`. Code's half of the removal counter moved into
the open backend's rows (`backendRowsU`, A) at the open. -/
def dataCodePostU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(∃ (i0 : Ino) (b : Bool) (o : Option (GName × GName)), dghostVar g.γk DFrac.discard (some i0) ∗
    ghostVar g.γfin (1 : Qp).half (b, o) ∗
    snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm))

/-- **The store's invariant and handles at `g`** (persistent; `Robust.isDataStore` at the crashed-side token
`g.γpre`, `PreDU`'s: the handover cell holds it until the crash, which spends it closing the invariant), and the request-id prefix's
invariant (decision R1: `RestDU`'s, which the store carries to the server, `dataU.serverRows.law`, and to the crash,
`idPfxInv_crash`), and F3's deployment premise (the file system does not fail on the member's directories,
`BootOps.lean`'s header: "carried by the components' handles") with the data directory's length bound. -/
def dataStoreInvU (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) : IProp GF :=
  iprop(inv dataN iprop(dataRepU c img g γd ∨ (crashed (hC := hG.goose_localGS.goose_crashGS) ∗ token g.γpre)) ∗
    dataHU c img g ∗ idPfxInv c.gen c.pfx ∗ ⌜Fs.FsNoErr ∧ Fs.DirFits c.dd⌝)

instance dataStoreInvU_persistent (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName) :
    Persistent (dataStoreInvU (GF := GF) c img g γd) := by
  unfold dataStoreInvU; infer_instance

/-- **`isDataStoreU`** (`DataUI`): the store at `γd` before the backend's open, exclusive by code's side. -/
def isDataStoreU (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ dataCodePreU c img g)

/-- (D3-10/D3-12) **The data directory's probe name `.touch` names nothing** at the row `x` (read at every entry,
`fun _ => True`: the claims' current names), as `TouchDirAll(cfg.DataDir)`'s success leaves it (`bootstrap.go:63`;
`IsDirWriteable` removes the probe it wrote, `client/pkg/fileutil/fileutil.go:36-45`). -/
def dataTouchD (x : Ino × DirCl × DataSub × backend.Data) : Prop :=
  x.2.1.val x.1 (fun _ => True) go!".touch" = none

/-- (D3-10/D3-12) **The member directory's probe name `.touch` names nothing** at the row `x`, once it names the
member directory, as `TouchDirAll(cfg.MemberDir())`'s success leaves it (`bootstrap.go:67`). -/
def dataTouchM (x : Ino × DirCl × DataSub × backend.Data) : Prop :=
  ∀ jm cm ss, x.2.2.1 = some (jm, cm, ss) → cm.val jm (fun _ => True) go!".touch" = none

/-- (D3-12) **Code's side before the open, the data directory touched** (`TouchDirAll(cfg.DataDir)` returned `nil`,
`bootstrap.go:63`): `dataCodePreU` with the dataDirs arm's row recording the data directory's `.touch` naming nothing
(`dataTouchD`) and not naming `member/snap` (bsnap: before `bootstrapSnapshot`), or the spine arm at `dataFSTouchUD`. -/
def dataCodePreUD (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(((∃ x : Ino × DirCl × DataSub × backend.Data,
      ⌜dataTouchD x ∧ Robust.DataSub.snapMade x.2.2.1 = false⌝ ∗ dataCodeFxU c img g x) ∨
      dataCodeFSUT c img g (dataFSTouchUD c img g)) ∗
    ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗ token g.γcq ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false)

/-- **`isDataStoreUD`** (`DataUI`, D3-12): the store at `γd` before the backend's open, the data directory touched
(`touchData`'s success; `touchMember`'s pre). -/
def isDataStoreUD (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ dataCodePreUD c img g)

/-- (F-D4-6) **Code's side before the open, `member` made**: `dataCodePreU` with the dataDirs arm's row naming the member
directory (`TouchDirAll(cfg.MemberDir())` returned, `bootstrap.go:67`), or the spine arm (which has it). (D3-12) Both
directories touched: the row records `.touch` naming nothing in each (`dataTouchD`, `dataTouchM`), the spine arm is at
`dataFSTouchUM`. (bsnap) Before `bootstrapSnapshot`: the row does not name `member/snap`. -/
def dataCodePreUM (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(((∃ x : Ino × DirCl × DataSub × backend.Data,
      ⌜(∃ jm cm ss, x.2.2.1 = some (jm, cm, ss)) ∧ dataTouchD x ∧ dataTouchM x ∧
        Robust.DataSub.snapMade x.2.2.1 = false⌝ ∗ dataCodeFxU c img g x) ∨
      dataCodeFSUT c img g (dataFSTouchUM c img g)) ∗
    ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗ token g.γcq ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false)

/-- **`isDataStoreUM`** (`DataUI`, F-D4-6): the store at `γd` before the backend's open, with `member` made
(`touchMember`'s success; `bootstrapSnapshot`'s pre). -/
def isDataStoreUM (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ dataCodePreUM c img g)

/-- (D3-14) **The spine arm's probe state after `bootstrapSnapshot`** (`bootstrap.go:69`, after both `TouchDirAll`s
returned `nil`, `:63-67`): the snapshot directory's invariant, `.touch` naming nothing in either directory. -/
def dataFSTouchUS (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (hd hm : NamesH) : IProp GF :=
  iprop(snapDirInvL (config.snapDirOf c.dd) c.γsd img (snapRmM g.γrm) ∗
    ⌜hd.cur !! go!".touch" = none ∧ hm.cur !! go!".touch" = none⌝)

/-- (D3-14, lead 2026-12-11) **Code's side before the open, the snapshot directory made** (`bootstrapSnapshot`
returned, `bootstrap.go:69`; `removeBackendDurably`, `:75`, and `bootstrapBackend`, `:101`, run there): the dataDirs
arm's row names `member/snap` (`snapMade`; its `dataRowCU` records both probes gone), or the spine arm at
`dataFSTouchUS`. -/
def dataCodePreUS (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) : IProp GF :=
  iprop(((∃ x : Ino × DirCl × DataSub × backend.Data,
      ⌜Robust.DataSub.snapMade x.2.2.1 = true⌝ ∗ dataCodeFxU c img g x) ∨
      dataCodeFSUT c img g (dataFSTouchUS c img g)) ∗
    ghostVar g.γfin 1 ((false, none) : Bool × Option (GName × GName)) ∗ token g.γct ∗ token g.γcq ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ ghostVar g.γwin ((1 : Qp).half) false)

/-- **`isDataStoreUS`** (`DataUI`, D3-14): the store at `γd` before the backend's open, after `bootstrapSnapshot`
(its post; `removeBackendDurably`'s pre and post; `bootstrapBackend`'s pre). -/
def isDataStoreUS (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ dataCodePreUS c img g)

/-- **`isDataStoreO`** (`DataUI`, C): the store at `γd` after the backend's open. -/
def isDataStoreO (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ dataCodePostU c img g)


/-- **`dataInvU`** (`DataUI`): the store's persistent part, what the run keeps for a crash. -/
def dataInvU (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd)

instance dataInvU_persistent (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : Persistent (dataInvU (GF := GF) c img γd) := by
  unfold dataInvU; infer_instance

theorem isDataStoreU_inv (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : isDataStoreU (GF := GF) c img γd ⊢ dataInvU c img γd := by
  unfold isDataStoreU dataInvU
  iintro ⟨%g, %hg, #Hs, -⟩
  iexists g; iframe Hs; ipureintro; exact hg

theorem isDataStoreO_inv (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) : isDataStoreO (GF := GF) c img γd ⊢ dataInvU c img γd := by
  unfold isDataStoreO dataInvU
  iintro ⟨%g, %hg, #Hs, -⟩
  iexists g; iframe Hs; ipureintro; exact hg

/-- **`snapU`** (`DataUI`): the snapshotter over the member's `snap` directory (`bootstrap.go:69`, `snap.New`), with the
snapshot directory's invariant pinned in the store's registry (route (A): allocated at `TouchDirAll(SnapDir)`). -/
def snapU (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) (ss : Loc) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗ snap.isSnapshotter ss (config.snapDirOf c.dd) ∗
    ∃ γk : GName, dataPin g.γps γk ∗ snapHandleU c img g γk)

instance snapU_persistent (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) (ss : Loc) : Persistent (snapU (GF := GF) c img γd ss) := by
  unfold snapU; infer_instance

/-- **`openCertU`** (`DataUI`; row D5, finding D5: a premise, `bootCert.law`): the open's certificate law at the
generation's mode `mfU g` (`openCertDefU`), for the server's cluster `cl`, at every batch limit `lim` (D3-5, the lead's
decision 2026-12-11: the open's limit is `storage.openLimit cfg` at the call's `cfg`, which `R.cfgOk` (directories only)
does not fix). -/
def openCertU (cl : Cluster) (γd : GName) : IProp GF :=
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ □ ∀ lim : w64, openCertDefU cl lim g)

/-- **`preFinU`** (`DataUI`; D3-16, I-F): `Finalize` has not run in the generation at `γd` (its one-shot `γpf` pending,
`preFinG`; `bootstrap.go:126`). `alloc` mints it, `Finalize` shoots it. -/
def preFinU (γd : GName) : IProp GF := iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ preFinG g.γpf)

instance preFinU_timeless (γd : GName) : Timeless (preFinU (GF := GF) γd) := by unfold preFinU; infer_instance

/-- **`finShotU`** (`DataUI`; D3-16, I-F): `Finalize` has started in the generation at `γd` (its one-shot shot,
`finShotG`; `bootstrap.go:126`). Persistent. -/
def finShotU (γd : GName) : IProp GF := iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ finShotG g.γpf)

instance finShotU_persistent (γd : GName) : Persistent (finShotU (GF := GF) γd) := by
  unfold finShotU; infer_instance

/-- The pending one-shot refutes the shot, at `γd`. -/
theorem preFinU_finShotU (γd : GName) : preFinU (GF := GF) γd ∗ finShotU γd ⊢ False := by
  unfold preFinU finShotU
  iintro ⟨⟨%g, %hg, H1⟩, ⟨%g', %hg', H2⟩⟩
  obtain rfl : g = g' := gnAt_agree hg hg'
  iapply preFinG_finShotG $$ [H1 H2]
  iframe H1 H2

/-- **The client mask** (`DataUI.M`): the file extension's update mask without the store's invariant, and (D3-11,
the data lead's decision 2026-12-11) without the backend files' invariants (`backend.dbNs p`, all below
`nroot.@"etcdBackendDb"`, `InvBbolt.lean:224`), so that the client's update can be committed inside `bootstrapBackend`'s
open of the backend file (`backend.newFileM`'s update runs without `dbNs path`, `InvNew.lean:497`). -/
def dataMU : CoPset := (Fs.osAuMask \ ↑dataN) \ ↑(ndot nroot "etcdBackendDb")

theorem memberUN_dataN : (↑memberUN : CoPset) ## ↑dataN := by
  unfold memberUN dataN; exact ndot_ne_disjoint nroot (by decide)

theorem memberUN_sub_dataMU : (↑memberUN : CoPset) ⊆ dataMU := by
  have h1 : (↑memberUN : CoPset) ## ↑Fs.osN := by unfold memberUN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑memberUN : CoPset) ## ↑Fs.osShN := by unfold memberUN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 := memberUN_dataN
  have h4 : (↑memberUN : CoPset) ## ↑(ndot nroot "etcdBackendDb") := by
    unfold memberUN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hq, hn⟩⟩,
    fun hn => h4 q ⟨hq, hn⟩⟩

theorem dataN_disj_dataMU : (↑dataN : CoPset) ## dataMU := by
  intro q ⟨_, hq⟩
  exact (Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 hq).1).2 (by assumption)

open Iris.ProgramLogic Iris.Std in
/-- **Nesting at an `os` step** (`Robust.dataStore_nest` over `dataAbsU γd ½`): the store opened with the token the `os`
step's opening lends, the client's update over the abstract state's half opened inside with the same token, both
closed at the step's abort or commit; the rest of the representation at the client's states `wa x` (abort) and
`wb x o` (commit) is what the `os` step's resources rebuild (`hRep`). What D2-D4 serve the client's `osAUncX` with. -/
theorem dataStoreU_nest {X Y A : Type} (c : DataNU) (img : w64 → backend.Data → IProp GF) (g : DataGU) (γd : GName)
    (wa : X → DA) (wb : X → A → DA) (Qc : X → A → IProp GF) (Mc M : CoPset)
    (αos : Y → IProp GF) (βos : Y → A → IProp GF)
    (hNc : (↑dataN : CoPset) ⊆ M) (hMc : Mc ⊆ M \ ↑dataN)
    (hRep : ∀ x, dataRestU (GF := GF) c img g (wa x) ⊢
      ∃ y, αos y ∗ ((αos y -∗ dataRestU c img g (wa x)) ∧ (∀ o, βos y o -∗ dataRestU c img g (wb x o)))) :
    ⊢ dataStoreInvU c img g γd -∗
      osAUncX (L := hG.goose_localGS) (fun x => dataAbsU γd (1 : Qp).half (wa x))
        (fun x o => dataAbsU γd (1 : Qp).half (wb x o)) Qc Mc -∗
      osAUncX (L := hG.goose_localGS) αos βos (fun _ o => iprop(∃ x, Qc x o)) M := by
  iintro #Hs Hc
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hinv, -, -, -⟩
  iapply osAUncX_coiter αos βos (fun _ o => iprop(∃ x, Qc x o))
    (osAUncX (L := hG.goose_localGS) (fun x => dataAbsU (GF := GF) γd (1 : Qp).half (wa x))
      (fun x o => dataAbsU (GF := GF) γd (1 : Qp).half (wb x o)) Qc Mc) M $$ [] Hc
  iintro !> Hc
  unfold osAUncXPre
  iintro Hnc
  imod inv_acc hNc $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%c0, Hw, Hrep⟩
  imod (fupd_mask_subseteq hMc) with Hmc
  ihave Hacc := osAUncX_unfold _ _ _ Mc $$ Hc
  unfold osAUncXPre
  imod Hacc $$ Hnc with ⟨%x, Hα, Hnc, Hcl⟩
  icases dataAbsU_agree γd _ _ _ _ $$ Hα Hw with %hc
  subst hc
  icases hRep x $$ Hrep with ⟨%y, Hos, Hback⟩
  imodintro
  iexists y
  iframe Hos Hnc
  isplit
  · iintro Hos
    icases Hback with ⟨Hb, -⟩
    ihave Hrep := Hb $$ Hos
    icases Hcl with ⟨Hab, -⟩
    imod Hab $$ Hα with Hc
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iunfold dataRepU; iexists (wa x); iframe Hw Hrep
    imodintro
    iexact Hc
  · iintro %o Hβ
    icases Hback with ⟨-, Hf⟩
    ihave Hrep := Hf $$ %o Hβ
    iunfold dataAbsU at Hα Hw
    imod ghostVar_update_halves (wb x o) γd _ _ $$ Hα Hw with ⟨Hα, Hw⟩
    icases Hcl with ⟨-, Hco⟩
    imod Hco $$ %o [Hα] with HQ
    · iunfold dataAbsU; iexact Hα
    imod Hmc with -
    imod Hclose $$ [Hw Hrep] with -
    · inext; ileft; iunfold dataRepU; iexists (wb x o); iunfold dataAbsU; iframe Hw Hrep
    imodintro
    iexists x
    iexact HQ

end store

/-! ## The open backend (`backendU`) -/

section backend
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`backendU`'s realization parameters** (the server's, fixed for the member's life): the server's cluster `cl` (the
batch lock's `metaTMR cl`, `bootIcLaw`'s), the write-back budget `N`. (The consistent-index link `Lk` and row `Ir` are
the caller's at `dataU.bootstrapBackend.spec`, B1, skeleton batch 3, and the configuration `cfg` the open used, skeleton
0e61152986: the indices of `backendU`/`finU`/`backendHoU`.) -/
structure BackendPU (GF : BundledGFunctors) where
  cl : Cluster
  N : Nat

/-- **`bootLeft N` without the open token** (`BootBackend.lean`'s `bootLeft`: the write-back tokens `bootstrap` leaves
the server): the open token `bOpen γ 1` is kept apart by `backendU` (`bkCloseU`), for the error arms' `Close`
(`bootstrap.go:113, :120, :127`; `bootstrappedBackend.Close`, `:180-182`). -/
def bootLeftW (N : Nat) (γ : backend.BNames) : IProp GF := iprop(ownToks γ.wb (N + 7))

/-- **The open backend's rows at the backend names `γB`, the open token apart** (`bootstrapBackend.spec`'s first-start
success post, `bootstrapBackend.lean:151`, at the generation's crash mode `mfU g`): the record `bk` (read-only), the
backend's rows `bootBackendRows` with the open's output `openOutM` in the path row (the commit invariant `cmtInvKc` at
`KBp`), the data's facts, and the constructor's post at the crash tag at `Finalize`'s stage `fin`:
* `false`, before `Finalize`: the constructor's post over the open's data `D` (`newPostKM` at `bootLeftW`) and
  `Finalize`'s write-back token;
* `true`, after it (`bootstrappedCluster.Finalize.spec`'s post, `bootstrap.go:584-599`): the membership buckets
  created (`bootGo.withMemBkts D`, `MustCreateBackendBuckets`, `schema/membership.go:171-178`), the tracked buckets
  idle (`bootNewPostIn`), the members buckets' claim tokens, and the backend `be` the cluster is tied to
  (`SetBackend`, `:588`).
At both stages (the data helper's decisions (A), (C), D30, 2026-12-11, for `dataU.serverRows.law`): code's share of the
backend path's name (`nameAtFQJ` at `srvRowShare`, beside the open's output, whose half of the generation's inode makes
it the path row `bPathQ`, `dataBPathQU`; landing 1, 2026-12-18: until then the row `bPathQ` itself, which with the
open's output would need more of the inode than the path side holds), code's half of the snapshot removal counter's
authority at 0 (the body holds the other, `dataRestU`), and code's share of the data and member directories with the
spine (`dataHalfKA`, route (A)): what `bootstrapBackend` moves out of code's pre-open side, and the server takes. -/
def backendRowsU (p : BackendPU GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (g : DataGU) (bkl : Loc)
    (i0 : Ino) (γB : BNames) (be : Loc) (fin : Bool) : IProp GF :=
  iprop(∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data)
      (Qo0 Qs0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF),
    bkl ↦□ bk ∗ ⌜d.γB = γB ∧ d.be = be ∧ bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
    bootBackendRows cfg bk γA cil d p.cl (Lk := Lk)
      (Hp := iprop(storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync'
        (bootQoS bk.beExist' Qo0 Qs0) i0 (mfU g) ∗
        ∃ J : Ino, onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare i0 J))) ∗
    -- (base bump to origin/lean 436a8909a5, lead 2026-12-11: the claim tie) the apply side's half of the backend's
    -- claim-key number at 0, from the open's post (`bootBackendNewM`'s `dghostVar ck ½`, `claimOfP_none`)
    dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
    monoNatAuthOwn g.γrm (1 : Qp).half 0 ∗ dataHalfKA cfg.DataDir' ∗
    ghostVar g.γfin ((1 : Qp).half.half) (fin, some (bOpenNames γB)) ∗
    (if fin then
      iprop(bootNewPostIn d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be
        (bootGo.withMemBkts D) ((mfU (GF := GF) g).at i0).tagOf ∗
        backend.rbClaimToks d.γB d.P membership.memberBkts)
     else
      iprop(backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR p.cl γA.ph γB d.P (Ir γB))) (bootLeftW p.N) d.be D
        ((mfU (GF := GF) g).at i0).tagOf ∗ backend.wbTok d.γB)))

/-- **The open backend's `Close` pieces** (`bootstrappedBackend.Close.spec`'s pre, `bootstrap.go:180-182`): the record
read-only, its backend `be`, the backend's persistent handles at the mode tag, and the whole open token. Kept by
`backendU` at both of `Finalize`'s stages (`Close` runs on `bootstrap`'s error arms and `NewServer`'s). -/
def bkCloseU (bkl : Loc) (γB : BNames) : IProp GF :=
  iprop(∃ (bk : bootstrappedBackend) (P : BParams) (W Pk : IProp GF) (be : Loc) (t : Option Ino),
    bkl ↦□ bk ∗
    ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
    backend.isBackend γB P W Pk be ∗ backend.isStopChansM γB P W Pk be t ∗ backend.bOpen γB 1)

/-- **`backendU`** (`DataUI`) at `Finalize`'s stage `fin` (skeleton D3-3, lead 2026-12-11): the store's persistent part,
code's half of the view at `opened` (the body's other half, at the backend file `i0` its name `db` names; D3-6, the data
lead's decision 2026-12-11: no step of `bootstrapBackend`'s triple has `notCrashed` after `backend.New` pins the commit
invariant `moved` needs, so the body stays `opened`, which D6's crash covers; `opened → moved`, if M2 needs it, at `Start`), the backend
file's one-shot shot at `i0`, the backend's `Close` pieces (`bkCloseU`), and half of `Finalize`'s stage at `fin`: unset
with the open backend's rows (`bootstrapBackend`'s post, what `Finalize` takes), or set (`Finalize` moved its rows into
`finU`, which `dataU.serverRows.law` consumes with this, returning `backendHoU`). -/
def backendU (c : DataNU) (img : w64 → backend.Data → IProp GF) (p : BackendPU GF) (γd : GName) (bkl : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (fin : Bool) : IProp GF :=
  iprop(∃ (g : DataGU) (J i0 : Ino) (γB : BNames) (be : Loc), ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗
    dataView g.toG (.opened, J, i0) ∗ dghostVar g.γk DFrac.discard (some i0) ∗ bkCloseU bkl γB ∗
    ghostVar g.γfin ((1 : Qp).half.half) (fin, some (bOpenNames γB)) ∗
    (if fin then iprop(emp) else backendRowsU p cfg Lk Ir g bkl i0 γB be false))

/-- **The `Close` pieces without the open token** (`bkCloseU` but `bOpen`): what the handover keeps of the record and
the backend's persistent handles once the server holds the open token (G2's `serverRows` lends it into `Hnew`). -/
def bkHandleHoU (bkl : Loc) (γB : BNames) : IProp GF :=
  iprop(∃ (bk : bootstrappedBackend) (P : BParams) (W Pk : IProp GF)
      (Pr : GMap GoString BktData → IProp GF) (be : Loc) (t : Option Ino),
    bkl ↦□ bk ∗
    ⌜bk.be' = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be⌝ ∗
    backend.isBackend γB P W Pk be Pr ∗ backend.isStopChansM γB P W Pk be t Pr)

/-- **`backendHoU`** (`DataUI`; the data helper's D3 finding, lead 2026-12-11): the open backend's handover part, what
`dataU.serverRows.law` returns for `ImgR.dataHandover` at `Start`: the store's persistent part, code's half of the view
at `opened` (D3-6), the backend file's one-shot shot, `Finalize`'s stage set, and the record and the backend's handles
(`bkHandleHoU`, the open token gone to the server). This ordinary instance leaves the public name and inode
indices unused. The born instance ties them to the run pin. -/
def backendHoU (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) (bkl : Loc)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (_γB : backend.BNames) (_i0 : Ino) : IProp GF :=
  iprop(∃ (g : DataGU) (J i0 : Ino) (γB : BNames), ⌜gnAt g γd⌝ ∗ dataStoreInvU c img g γd ∗
    dataView g.toG (.opened, J, i0) ∗ dghostVar g.γk DFrac.discard (some i0) ∗
    ghostVar g.γfin (1 : Qp).half (true, some (bOpenNames γB)) ∗
    bkHandleHoU bkl γB)

/-- **`finU`** (`DataUI`): what `Finalize` (`bootstrap.go:584-599`) leaves of the open backend at the real backend `be`:
its rows after `Finalize` (`backendRowsU … true`: the membership buckets created, the cluster tied to `be`), which
`dataU.serverRows.law` consumes. -/
def finU (p : BackendPU GF) (γd : GName) (bkl : Loc) (be : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    IProp GF :=
  iprop(∃ (g : DataGU) (i0 : Ino) (γB : BNames), ⌜gnAt g γd⌝ ∗ backendRowsU p cfg Lk Ir g bkl i0 γB be true)

end backend

/-! ## The interface -/

section fam
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`ImgR.FD`** (row D1): the boot-stage data store of the member whose names are `c`, at the generation's image
predicate `img L` (img family, lead 2026-12-11), at the server's parameters `p`
and a batch limit `lim` (unused since D3-5: `openCertU` holds at every limit), in generation `L`, at the program's local context
(`Robust.atCtxD L`, as `RestDU`'s rows and the WAL helper's `FW`). -/
def FDU (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) : DataUI GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  { isDataStoreU := isDataStoreU c (img L)
    isDataStoreUD := isDataStoreUD c (img L)
    isDataStoreUM := isDataStoreUM c (img L)
    isDataStoreUS := isDataStoreUS c (img L)
    isDataStoreO := isDataStoreO c (img L)
    dataInvU := dataInvU c (img L)
    backendU := fun γd bk Lk _ _ => backendU c (img L) p γd bk Lk
    backendHoU := backendHoU c (img L)
    snapU := snapU c (img L)
    openCertU := openCertU p.cl
    preFinU := preFinU
    preFinU_timeless := preFinU_timeless
    finShotU := finShotU
    finShotU_persistent := finShotU_persistent
    -- (P0) M1's removal counter `g.γrm` as the floor `γd` pins
    pinF := fun γd γm => iprop(⌜∃ g : DataGU, gnAt g γd ∧ g.γrm = γm⌝)
    pinF_persistent := fun _ _ => by infer_instance
    pinF_agree := fun γd γ1 γ2 => by
      iintro %h1 %h2
      ipureintro
      obtain ⟨g1, hg1, rfl⟩ := h1
      obtain ⟨g2, hg2, rfl⟩ := h2
      rw [gnAt_agree hg1 hg2]
    Rm := fun _ γm => snapRmM γm
    -- (Data/K1 lead 36) M1's open needs nothing of the link
    openLinkU := fun _ _ _ => iprop(True)
    openLinkU_persistent := fun _ _ _ => by infer_instance
    cl := p.cl
    finU := finU p
    M := dataMU }

theorem FDU_M (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) :
    (↑memberUN : CoPset) ⊆ (FDU c img p lim L).M := memberUN_sub_dataMU

end fam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
