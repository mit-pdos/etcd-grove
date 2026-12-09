/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-first/2026-12-09`, not for landing).** The pieces of `I_comp`'s
first start (`CompLaws.lean`'s `I_comp_first`, (2) boot's `.fresh` arm `I_comp_boot_fresh`) that do not depend on the
open design points (`SCAFFOLD.md`, "I_comp", H7-first):
- `compWalNone_of_freshA`: a fresh WAL area (`walAreaFreshA`, the start's `memberAreasFresh0`) is the WAL component at
  rest at `.none` (`walRepC`), the area's invariants `walAreaInv` (`compDiskF`'s), the area's exclusive rows
  (`walAreaFreshAK`) and its crash token;
- `compGeo_intro`: the geometry G1-G5 from the start's facts (G5 from the data directory's `DirFits`);
- `compDataIdle_fresh`: an empty data directory, wholly claimed, is the data component at rest for a fresh member at
  the empty abstract state (`dataIdleFresh`'s first arm);
- `compLife_alloc`: the lifecycles' names allocated at a first start (the WAL's `walFresh` at `.none`, both halves;
  the data's `dataFresh` at `.absent`, the member's half), the data carry at the empty abstract state.

Defs tier: lemmas only (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs DataAbs DataN DataCl WalFresh DbFresh phaseOk freshTie walRepC dataFresh
  dataIdle dataIdleFresh dataCarry dataKBLeft dataSnapsC)

/-! ## The WAL area at a first start -/

section wal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A fresh WAL area is the WAL component at rest at `.none`** (`walRepC`'s first arm, at the area's absent
directory: no WAL, `o = none`), with the area's persistent invariants `walAreaInv` (out of `walAreaOk`), and gives back
the area's exclusive rows (`walAreaFreshAK`: the root's claims, the reservation, the call permission, the lock's
unlocked token) and its crash token, which `wal.Create.specSrv` takes. -/
theorem compWalNone_of_freshA (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊢
      walRepC a .none ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Ht, Hab⟩
  ihave #Hok : WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r $$ [Hk]
  · iunfold walAreaFreshAK at Hk
    icases Hk with ⟨-, #Hok, -⟩
    iexact Hok
  isplitl [Hab]
  · simp only [walRepC]
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, Ho, Hi, %hle⟩
    iexists WalFs.incOf I a.dir, (none : Option WalDur)
    isplitl [Ho Hi]
    · iunfold WalFs.walDirIsI
      iexists M, I
      iframe Ho Hi
      ipureintro; exact ⟨hle, rfl⟩
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh
  iframe Hk Ht

end wal

/-! ## The geometry -/

section geo
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The member's geometry from the start's facts** (G1-G5, `compGeo`): the data directory not the area's root, the
area's root a root, the WAL directory the area's `wal`, the data directory clean and absolute, and (G5) the snapshot
files' paths fit, from the data directory's `DirFits` (`dirFits_memberDataDir` at a deployment's member). -/
theorem compGeo_intro (c : DataN) (a : WalA GF) (h1 : c.dd ≠ a.r) (h2 : (a.r, a.jr) ∈ a.R)
    (h3 : WalFs.InArea a.r a.dir go!"wal") (h4 : cleanAbsPath c.dd) (h5 : Fs.DirFits c.dd) : compGeo c a :=
  ⟨h1, h2, h3, h4, fun i => snap.pathFits_snapDBPath h5 i⟩

end geo

/-! ## The data directory and the lifecycles at a first start -/

section data
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **An empty data directory, wholly claimed, is the data component at rest for a fresh member** (`dataIdle … false`
at the empty abstract state `DataAbs.empty`: `dataIdleFresh`'s first arm, no `member`, at the start's whole claim on
the data directory `jd`, empty and settled). At the ambient file-extension instances (a caller holding the claim at an
area's instances `a.ext` rewrites by `a.has.sem_eq`, as `CrashImageKRFHolds.lean`'s `hext`). -/
theorem compDataIdle_fresh (L : GooseLocalGS GF) (c : DataN) (cl : DataCl GF) (jd : Fs.Ino) (h : Fs.NamesH)
    (hR : (c.dd, jd) ∈ c.R) (hs : namesSettled jd h) (he : ∀ b, h.cur !! b = none) :
    Fs.osNames (L := Perennial.EtcdGrove.Robust.atCtxD L) jd (.except []) (DFrac.own 1) h ⊢
      dataIdle L c cl false DataAbs.empty := by
  iintro Hn
  unfold dataIdle
  isplitr
  · ipureintro; rfl
  simp only [Bool.false_eq_true, ↓reduceIte]
  iunfold dataIdleFresh
  iexists jd, h, false
  isplitr
  · ipureintro; exact ⟨hR, hs⟩
  isplitr
  · ipureintro; intro b hb; rw [he b] at hb; cases hb
  isplitr
  · iunfold touchLeft; ileft; ipureintro; exact he _
  ileft
  iframe Hn
  ipureintro; exact ⟨he _, rfl, rfl⟩

/-- **The lifecycles at a first start** (`compDiskF`'s ghost rows): the WAL's lifecycle `walFresh` at `.none`, both
halves (the member invariant's and the WAL store's), the data's `dataFresh` at `.absent` (the member's half; the
component's half in the carry), and the carry `dataCarry … false` at the empty abstract state (the index floor at `0`,
no received image), at fresh names for the given roots, data directory and remaining data names (`γdr`, `γd`). -/
theorem compLife_alloc (L : GooseLocalGS GF) (cl : DataCl GF) (R : Fs.Roots) (rw dd : GoString) (γdr γd : GName) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ |==> ∃ N : CompN, ⌜N.c.R = R ∧ N.c.rw = rw ∧ N.c.dd = dd ∧ N.c.γdr = γdr ∧ N.c.γd = γd⌝ ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half WalFresh.none ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half WalFresh.none ∗
      dataFresh N.c.γf (1 : Qp).half DbFresh.absent ∗ dataCarry L N.c cl false DataAbs.empty := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  imod Perennial.EtcdGrove.Robust.walFresh_alloc (GF := GF) WalFresh.none with ⟨%γwf, Hw1, Hw2⟩
  imod dghostVar_alloc (GF := GF) (some DbFresh.absent : Option DbFresh) with ⟨%γf, Hf⟩
  icases dghostVar_split γf (some DbFresh.absent : Option DbFresh) (DFrac.own (1 : Qp).half)
    (DFrac.own (1 : Qp).half) $$ [Hf] with ⟨Hf1, Hf2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hf
  imod mono_nat_own_alloc (GF := GF) 0 with ⟨%γix, Hix, -⟩
  imod ghost_map_alloc_empty (GF := GF) (K := w64) (V := backend.Data) with ⟨%γs, Hs⟩
  imodintro
  iexists ⟨⟨R, rw, dd, γdr, γs, γd, γf, γix⟩, γwf⟩
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iframe Hw1 Hw2
  isplitl [Hf1]
  · unfold dataFresh; iexact Hf1
  unfold dataCarry
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitl [Hf2]
  · isplitl [Hf2]
    · iexists DbFresh.absent
      isplitl [Hf2]
      · unfold dataFresh; iexact Hf2
      ipureintro
      exact ⟨DbFresh.absent, ⟨rfl, rfl⟩, fun _ h => h⟩
    iapply Perennial.EtcdGrove.Robust.dataKBLeft_gone cl (d := DataAbs.empty) rfl
  isplitl [Hix]
  · iexists 0
    iframe Hix
    ipureintro; intro D hD; simp [DataAbs.empty] at hD
  iunfold dataSnapsC
  ileft
  iexists (∅ : GMap w64 backend.Data)
  iframe Hs
  isplitr
  · ipureintro; intro i D hD; simp [DataAbs.empty] at hD
  simp only [DataAbs.empty]
  iapply BigSepM.bigSepM_empty.2
  iempintro

end data

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
