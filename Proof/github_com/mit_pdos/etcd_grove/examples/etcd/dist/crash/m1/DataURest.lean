/- Lean-first (no Rocq counterpart).

**Milestone 1, the data directory at rest and the pre-handover token (row D1's `RestD`, `PreD`; etcd-grove-d4 hSC,
2026-12-11).**

* `RestDU c img L d` (I-B, I-F; the closed files of generation `L`, at its image `img L`; `RestDUi` at a fixed image): the abstract state at rest and reachable without
  a received image (`pend`, `snaps`, `ren` empty), every backend it holds a boot stage (I-F at `w = none`/unsaved:
  `DECISIONS.md` item 3), the data directory's rows at rest (`dataIdleU`, file-level, a `DataCl`-free copy of
  `Robust.dataIdleFresh` with the spine arm's claims tied to their probe leftovers: the claims on `dd`, `member`,
  `member/snap`, the name `db` and its file at `d.db`, the snapshot directory raw at the network's image certificate
  `img`), the data root's rights (`dataRootU`), and the request-id prefix's invariant at `L` (`idPfxInv`, decision R1:
  the generator's generation-local invariant travels with the data store, `idutil/Defs.lean:644`).
* `PreDU γd` (design §3, the one-way handover; `FreshSpecs.preT`): the generation's exclusive pre-handover token, at the
  names `γd` carries (`gnAt`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBase
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapDbU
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
names (`gen`, `pfx`: `idPfxInv`, decision R1). (D10 Q1 P3, ledger 2026-12-11) And I-L's payload's configuration, for
the born arms (`dsKB (Conf := c.Conf) (confAt := c.confAt) c.γ r c.confOf`, skel `DataStoreKB`): K1's ConfState type,
its value at a committed prefix and at a backend's data (B12), and the server's raft names (`dbCert`'s `γ`; ledger
2026-12-11 "`dbCert`": `cl` until then, now `DataNU.cl`). -/
structure DataNU [GooseExts] where
  rw : GoString
  dd : GoString
  γsd : GName
  gen : GName
  pfx : w64
  Conf : Type
  confAt : List LogEntry → Conf
  confOf : backend.Data → Conf
  γ : SrvRaft
  /-- (I-S; WAL lead 50, 2026-12-13, codex-1 #92 7678499324) the member's floor registry (`floorReg`,
  `m1/DataFloorDefs.lean`): fixed for the member's life (`ClusterNames.fr` at its id), so the same after any number of
  crashes before `Start`. -/
  γr : GName

/-- The raft cluster of a member's data names: its server raft names' (`γ.cl`). -/
abbrev DataNU.cl [GooseExts] (c : DataNU) : Cluster := c.γ.cl

/-- `dataIdleFresh`'s names at the file system's roots `R` (the machine's, `ServerStart`'s: existential in `RestDU`,
the generation's in the store, `DataGU.R`): the life-long overlay names it does not read (`γf`, `γix`, `γrm`) at 0. -/
def DataNU.toN [GooseExts] (c : DataNU) (R : Roots) : Robust.DataN := ⟨R, c.rw, c.dd, c.γsd, 0, 0, 0⟩

theorem DataNU.toN_R [GooseExts] (c : DataNU) (R : Roots) : (c.toN R).R = R := rfl
theorem DataNU.toN_dd [GooseExts] (c : DataNU) (R : Roots) : (c.toN R).dd = c.dd := rfl
theorem DataNU.toN_γd [GooseExts] (c : DataNU) (R : Roots) : (c.toN R).γd = c.γsd := rfl

/-- (D3-18, the data lead's decision 2026-12-11; every-crash form, OPEN2-1, coordinator's OK 2026-12-11) **A first
start's data and member directories name only the probe and the child, at every crash of their claims' histories**
(I-F): in Go only `.touch` is ever written in them (`IsDirWriteable`, `client/pkg/fileutil/fileutil.go:36-45`: `WriteFile`
then `Remove` of `.touch`; `bootstrap.go:63-69`: `TouchDirAll` and the `MkdirAll`s are a first start's only writes to
them), so every crash keeping the entries `K` of the off-spine claims `hd` (data dir, `.except [member]`) and `hm`
(member dir, `.except [snap]`) finds nothing but `.touch` (and the child, which the spine holds). Stated at every
`valAfter K` (as `touchAllU`, `dataLeftP`), not at `cur`: the claims are not settled while the probe's entries are
logged on them, and a crash reads them at `valAfter K`. What `dataHalfKA`'s pure part needs in the spine arm. -/
def dataLeftNamesU [GooseExts] (jd jm : Ino) (hd hm : NamesH) : Prop := ∀ K : Nat → Prop,
  (∀ b, (hd.valAfter jd K b).isSome → b ∈ [go!".touch", go!"member"]) ∧
  (∀ b, (hm.valAfter jm K b).isSome → b ∈ [go!".touch", go!"snap"])

section idle
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The member directory at rest for a fresh member** (`Robust.dataMemberIdle` without the client record `DataCl`,
replacing `clImgU`, audit V31): the probe, and `member/snap` absent, with the whole claims on the data and member
directories (`jd` at `h`, `jm` at `hm`), or present at `js`: the two directories' claims but on the path
(`.except [member]`, `.except [snap]`), **settled, each with its leftover probe `.touch` at the claim's own history**
(F-D4-3, 2026-12-11: `TouchDirAll.spec`'s `.dir` pre takes the claim and `WalFs.tmpEnt` of its `.touch` at one history;
`IsDirWriteable`, `client/pkg/fileutil/fileutil.go:36-45`, writes `dir/.touch` and then removes it, so a crash between
the two leaves the file), with the member directory's spine to `js` (`osSpineDur jm [snap] js`: ties `jm` to the
path; (F-D4-9) and `osSpineDur jd [member] jm`, the path's `member` is `jm`, `bootstrap.go:68`), the path durable, the claim on `db` and the snapshot directory held raw at the roots with the snapshot map's
authority, at the network's image certificate `img` (the realization's, the member's `γn.N.img`; the lead's decision
2026-12-11, replacing `clImgU`) and removal facts `False` (no `ReleaseSnapDBs` runs
before the birth). (The first arm's `touchLeft h` and `touchLeft hm` are at the claims' histories in arms 1-2; in arm 3
`h` and `hm` only record the path's names.) (D3-19, the data lead's decision (a) 2026-12-11) The file at `db` is
`dataSnapDbIdleHU` (I-F: a crash leaves the backend file settled and, unless `init`'s leftover, a non-empty bolt
image, `dbKeepFS_crashDU`), what the next first start's crash-mode `Open` takes (`bootstrap.go:101`, `:326`). -/
def dataMemberIdleU (L : GooseLocalGS GF) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (jd : Ino) (h : NamesH) (jm : Ino)
    (hm : NamesH) (blank : Bool) (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(⌜namesIn hm [go!".touch", go!"snap"]⌝ ∗ touchLeft hm ∗
    ((osNames (L := Robust.atCtxD L) jd (.except []) (DFrac.own 1) h ∗
      osNames (L := Robust.atCtxD L) jm (.except []) (DFrac.own 1) hm ∗
      ⌜hm.cur !! go!"snap" = none ∧ blank = false ∧ o.getD ∅ = ∅⌝ ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit)) ∨
     ∃ (js : Ino) (hs : NamesH), ⌜hm.cur !! go!"snap" = some (.dir js) ∧ namesSettled js hs⌝ ∗
       (∃ hd' hm' : NamesH, ⌜namesSettled jd hd' ∧ namesSettled jm hm' ∧ dataLeftNamesU jd jm hd' hm'⌝ ∗ osSpineDur jd [go!"member"] jm ∗
         osSpineDur jm [go!"snap"] js ∗
         osNames (L := Robust.atCtxD L) jd (.except [go!"member"]) (DFrac.own 1) hd' ∗ touchLeft hd' ∗
         osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own 1) hm' ∗ touchLeft hm') ∗
       osSpineDur jd [go!"member", go!"snap"] js ∗ Robust.dataSnapCall L c ∗
       osNames (L := Robust.atCtxD L) js (.only [go!"db"]) (DFrac.own 1) hs ∗ dataSnapDbIdleHU hs blank o ∗
       snapCrash.snapDirRaw c.R (config.snapDirOf c.dd) c.γd img
         (fun _ : w64 => iprop(False))))

/-- **The data directory at rest for a fresh member** (`Robust.dataIdleFresh` without `DataCl`; the claims in the arms,
`dataMemberIdleU`), at the abstract `db` `o`. -/
def dataIdleU (L : GooseLocalGS GF) (c : Robust.DataN) (img : w64 → backend.Data → IProp GF) (o : Option backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∃ (jd : Ino) (h : NamesH) (blank : Bool), ⌜(c.dd, jd) ∈ c.R ∧ namesSettled jd h⌝ ∗
    ⌜namesIn h [go!".touch", go!"member"]⌝ ∗ touchLeft h ∗
    ((osNames (L := Robust.atCtxD L) jd (.except []) (DFrac.own 1) h ∗
      ⌜h.cur !! go!"member" = none ∧ blank = false ∧ o.getD ∅ = ∅⌝ ∗ ghostMapAuth c.γd 1 (∅ : GMap w64 Unit)) ∨
     ∃ (jm : Ino) (hm : NamesH), ⌜h.cur !! go!"member" = some (.dir jm) ∧ namesSettled jm hm⌝ ∗
       dataMemberIdleU L c img jd h jm hm blank o))

/-- (img family, lead 2026-12-11) **The member directory at rest at a weaker image predicate**: only the raw
snapshot directory names `img` (`snapCrash.snapDirRaw_mono`). -/
theorem dataMemberIdleU_img (L : GooseLocalGS GF) (c : Robust.DataN) (img img' : w64 → backend.Data → IProp GF)
    (jd : Ino) (h : NamesH) (jm : Ino) (hm : NamesH) (blank : Bool) (o : Option backend.Data) :
    ⊢ □ (∀ i D, img i D -∗ img' i D) -∗ dataMemberIdleU L c img jd h jm hm blank o -∗
      dataMemberIdleU L c img' jd h jm hm blank o := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hi H
  iunfold dataMemberIdleU at H
  iunfold dataMemberIdleU
  icases H with ⟨%hn, Ht, (Ha | ⟨%js, %hs, %hjs, Hcl, #Hsp, Hcall, Hdbn, Hdbi, Hraw⟩)⟩
  · isplitr; · ipureintro; exact hn
    iframe Ht; ileft; iexact Ha
  · isplitr; · ipureintro; exact hn
    iframe Ht; iright
    iexists js, hs
    iframe Hcl Hsp Hcall Hdbn Hdbi
    isplitr; · ipureintro; exact hjs
    iapply (snapCrash.snapDirRaw_mono c.R (config.snapDirOf c.dd) c.γd img img'
      (fun _ : w64 => iprop(False)) (fun _ : w64 => iprop(False))) $$ Hi [] Hraw
    iintro !> %i Hf; iexact Hf

/-- (img family) **The data directory at rest at a weaker image predicate** (`dataMemberIdleU_img`). -/
theorem dataIdleU_img (L : GooseLocalGS GF) (c : Robust.DataN) (img img' : w64 → backend.Data → IProp GF)
    (o : Option backend.Data) :
    ⊢ □ (∀ i D, img i D -∗ img' i D) -∗ dataIdleU L c img o -∗ dataIdleU L c img' o := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hi H
  iunfold dataIdleU at H
  iunfold dataIdleU
  icases H with ⟨%jd, %h, %blank, %hj, %hn, Ht, (Ha | ⟨%jm, %hm, %hjm, Hm⟩)⟩
  · iexists jd, h, blank
    isplitr; · ipureintro; exact hj
    isplitr; · ipureintro; exact hn
    iframe Ht; ileft; iexact Ha
  · iexists jd, h, blank
    isplitr; · ipureintro; exact hj
    isplitr; · ipureintro; exact hn
    iframe Ht; iright
    iexists jm, hm
    isplitr; · ipureintro; exact hjm
    iapply (dataMemberIdleU_img L c img img' jd h jm hm blank o) $$ Hi Hm

end idle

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
  iprop(osInv (L := Robust.atCtxD L) ∗ osAboveInv (L := Robust.atCtxD L) ∗ osSharedInv (L := Robust.atCtxD L) R ∗ ∃ jd : Ino, osPathS (L := Robust.atCtxD L) R c.dd (DFrac.own 1) jd ∗
    (osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) 1 ∨ ∃ js : Ino, osSpineDur jd [go!"member", go!"snap"] js))

/-- **The data directory at rest in generation `L`, at a fixed image predicate `img`** (row D1's `RestD`; see the
header), at the machine's roots `R` (existential: the start state's, `ServerStart`, not known when the realization is
chosen). -/
def RestDUi (c : DataNU) (img : w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (d : DA) : IProp GF :=
  iprop(⌜d.pend = .none ∧ d.snaps = ∅ ∧ d.ren = .none ∧ d.prov = .none ∧ ∀ D, d.db = some D → bootStageB D⌝ ∗
    (∃ R : Roots, dataIdleU L (c.toN R) img d.db ∗ dataRootU c L R) ∗
    idPfxInv (hG := ⟨G, Robust.atCtxD L⟩) c.gen c.pfx)

/-- **The data directory at rest in generation `L`** (row D1's `RestD`), at the generation's image predicate `img L`
(img family, lead 2026-12-11: the network's image depends on the generation's heap, `srvImageM γ`, so the store's
image is per generation; a crash transfers it, the crash rows' premise `□ ∀ i D, img L i D -∗ img L' i D`). -/
def RestDU (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    IProp GF :=
  RestDUi c (img L) L d

/-- (img family) `RestDUi` at a weaker image predicate (`dataIdleU_img`). -/
theorem RestDUi_img (c : DataNU) (img img' : w64 → backend.Data → IProp GF) (L : GooseLocalGS GF) (d : DA) :
    ⊢ □ (∀ i D, img i D -∗ img' i D) -∗ RestDUi (G := G) c img L d -∗ RestDUi c img' L d := by
  iintro #Hi H
  iunfold RestDUi at H
  iunfold RestDUi
  icases H with ⟨%hd, ⟨%R, Hidle, Hroot⟩, #Hid⟩
  isplitr; · ipureintro; exact hd
  iframe Hid
  iexists R
  iframe Hroot
  iapply (dataIdleU_img L (c.toN R) img img' d.db) $$ Hi Hidle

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
