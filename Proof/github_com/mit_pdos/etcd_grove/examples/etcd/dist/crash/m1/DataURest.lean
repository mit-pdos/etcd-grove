/- Lean-first (no Rocq counterpart).

**Milestone 1, the data directory at rest and the pre-handover token (row D1's `RestD`, `PreD`; etcd-grove-d4 hSC,
2026-12-11).**

* `RestDU L c d` (I-B, I-F; the closed files of generation `L`): the abstract state at rest and reachable without a
  received image (`pend`, `snaps`, `ren` empty; M1 receives no `.snap.db`, `snap/db.go:39-80` never runs), every backend
  it holds a boot stage (I-F at `w = none`/unsaved: `DECISIONS.md` item 3), the data directory's rows at rest
  (`Robust.dataIdleFresh`, file-level: the claims on `dd`, `member`, `member/snap`, the name `db` and its file at
  `d.db`), and the request-id prefix's invariant at `L` (`idPfxInv`, decision R1: the generator's generation-local
  invariant travels with the data store, `idutil/Defs.lean:644`).
  `dataIdleFresh` is stated over a client record `DataCl` but reads only its image certificate `imgC` (the raw snapshot
  directory's certified leftovers); `clImgU` sets it to `False`, the true claim that no `.snap.db` is on disk in
  milestone 1 (see `clImgU`), so the at-rest crash lemmas (`dataIdleFresh_crash12`, `dataIdleFresh_crash3`, generic in
  the record) apply as they are.
* `PreDU γd` (design §3, the one-way handover; `FreshSpecs.preT`): the generation's exclusive pre-handover token, at the
  names `γd` carries (`gnAt`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBase
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.PfxCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

/-- **The member's data names, fixed for its life** (realization parameters; `server/config/config.go:300-352`): the
WAL root's path `rw` (outside the region), the data directory `dd`, the snapshot
directory's saved-indices map `γsd` (raft's snapshot map's authority, `snapDir_init`'s), and the request-id prefix's
names (`gen`, `pfx`: `idPfxInv`, decision R1). -/
structure DataNU where
  rw : GoString
  dd : GoString
  γsd : GName
  gen : GName
  pfx : w64

/-- `dataIdleFresh`'s names at the file system's roots `R` (the machine's, `ServerStart`'s: existential in `RestDU`,
the generation's in the store, `DataGU.R`): the life-long overlay names it does not read (`γf`, `γix`, `γrm`) at 0. -/
def DataNU.toN (c : DataNU) (R : Roots) : Robust.DataN := ⟨R, c.rw, c.dd, c.γsd, 0, 0, 0⟩

section clImg
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **The image-certificate carrier** for `dataIdleFresh` (audit justification, 2026-12-11; to be replaced by a
`DataCl`-free copy of the at-rest rows, the lead's option (a)).
* Which field is read: `dataIdleFresh`/`dataMemberIdle` (`robust/DataRep.lean:2717-2745`) read only `cl.imgC`, as the
  image predicate of `snapCrash.snapDirRaw` (`SnapDirRaw.lean:111-113`), whose body (`bodyG`, `:77-80`) holds, for every
  `<i>.snap.db` file the raw snapshot directory has, `img i D`. Every other field of the record is set vacuously and is
  never read by them.
* What `imgC := False` claims: the snapshot directory at rest holds no `<i>.snap.db` file. It is a claim about the
  files, not a vacuous premise. It is true on every reachable path of milestone 1:
  - a `.snap.db` is written only by `Snapshotter.SaveDBFrom` (fork `ffcd2bf6e`, `server/etcdserver/api/snap/db.go:39-80`);
  - its only caller is rafthttp's snapshot handler (`api/rafthttp/http.go:279`), mounted only by the peer server that
    serves `EtcdServer.RaftHandler()`;
  - the boot-only program `MainBootOnly` (`examples/etcd/dist/server/server.go:107-128`) calls only `NewServer` and
    returns: "the server is not started and nothing is served". `NewServer`'s `tr.Start()`/`AddPeer`
    (`server.go:426-437`) start outgoing streams only; they receive no snapshot;
  - the first generation's directory is empty (`FreshSpecs.first`), and the at-rest and boot crashes keep the files.
  Milestone 2 (theorem A, where a peer's snapshot can land before the birth) needs the real certificate here. -/
def clImgU : Robust.DataCl GF where
  KBc := fun _ _ => iprop(False)
  imgC := fun _ _ => iprop(False)
  idx := fun _ => 0
  hKBt := fun _ _ => by infer_instance
  hImgT := fun _ _ => by infer_instance
  KBat := fun _ _ _ _ => by iintro H; iexact H
  C := ⟨fun _ => True⟩
  IC := fun _ _ => iprop(False)
  Out := fun _ => iprop(False)
  KBord := fun _ _ => by iintro H; iexfalso; iexact H
  KBnone := iprop(False)
  KBpre := fun _ => by iintro ⟨H, -⟩; iexfalso; iexact H
  KBown := iprop(True)
  hKOt := by infer_instance
  KBdrop := fun _ _ => by iintro -; itrivial
  hKNt := by infer_instance

end clImg

section rest
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The data directory's root rights at rest** (the old split's `compLeftRows` data part, `C/CompRealize.lean:518-549`,
moved to the data side): the file system's shared invariant at the roots, the whole path claim on the root `dd`, and the
root's whole call permission (before `member/snap` is durable: `TouchDirAll`'s and the `Mkdir`s' calls run through it) or
the durable spine `member/snap` (after; `dataIdleFresh`'s third arm keeps a share of the snapshot directory's key). -/
def dataRootU (c : DataNU) (L : GooseLocalGS GF) (R : Roots) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(osSharedInv (L := Robust.atCtxD L) R ∗ ∃ jd : Ino, osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own 1) jd ∗
    (osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) 1 ∨ ∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js))

/-- **The data directory at rest in generation `L`** (row D1's `RestD`; see the header), at the machine's roots `R`
(existential: the start state's, `ServerStart`, not known when the realization is chosen). -/
def RestDU (c : DataNU) (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  iprop(⌜d.pend = .none ∧ d.snaps = ∅ ∧ d.ren = .none ∧ ∀ D, d.db = some D → bootStageB D⌝ ∗
    (∃ R : Roots, Robust.dataIdleFresh L (c.toN R) (clImgU (GF := GF)) d.db ∗ dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- **The pre-handover token** (row D1's `PreD`, C13; `FreshSpecs.preT`). -/
def PreDU (L : GooseLocalGS GF) (γd : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iprop(∃ g : DataGU, ⌜gnAt g γd⌝ ∗ token g.γpre)

instance PreDU_timeless (L : GooseLocalGS GF) (γd : GName) : Timeless (PreDU (G := G) L γd) := by
  unfold PreDU; infer_instance

/-- Two pre-handover tokens of one store are refuted (exclusive). -/
theorem PreDU_excl (L : GooseLocalGS GF) (γd : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ PreDU (G := G) L γd -∗ PreDU (G := G) L γd -∗ False := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro H1 H2
  unfold PreDU
  icases H1 with ⟨%g, %hg, H1⟩
  icases H2 with ⟨%g', %hg', H2⟩
  have := gnAt_agree hg hg'
  subst this
  iapply token_exclusive $$ H1 H2

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
