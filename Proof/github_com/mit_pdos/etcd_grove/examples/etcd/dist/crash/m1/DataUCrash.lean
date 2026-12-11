/- Lean-first (no Rocq counterpart).

**Milestone 1, the data store's crash** (rows D6, D8; etcd-grove-d4 hSC, 2026-12-11).

* `dataInU` (the crash glue's data input, `WalU.lean`'s `dataIn` on `d4-m1-wal` @ `56e03cbe8a`, stated at
  `Robust.atCtxD`, which is `etcd_dist.atCtx`): what the file system's crash leaves the data root.
* `restDU_crash` (row D8, `BootRest.restTransfer`'s data part): the data directory at rest crosses a crash at the same
  abstract state (I-B, I-F: a crash keeps what closed files hold; `dataIdleU_crash`), the request-id prefix's invariant
  with it (`idPfxInv_crash`, decision R1).

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUIdleCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.LendRoots
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

theorem DataNU.toN_R (c : DataNU) (R : Roots) : (c.toN R).R = R := rfl
theorem DataNU.toN_dd (c : DataNU) (R : Roots) : (c.toN R).dd = c.dd := rfl

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **What the crash leaves the data root** (the crash glue's `dataIn`, `WalU.lean` on `d4-m1-wal`, verbatim at
`atCtxD`): the new generation's claims on every directory under the data root (`Js`), the shared mode's invariant at
both generations, the data root's call permission, `osInv` and the dispenser above the roots at the new one, the root's
path claim there, and the crash's rest (its deleted files `D` none under the data root). -/
def dataInU (L L' : GooseLocalGS GF) (Q : OsState → OsState → Prop) (R : Roots) (dd : GoString) (V' : Hist) :
    IProp GF :=
  iprop(∃ (D Js : List Ino), ⌜V'.2 = [] ∧ TreeWf R V'.now ∧
      (∀ jd, (dd, jd) ∈ R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js) ∧
      (∀ jd, (dd, jd) ∈ R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i))⌝ ∗
    crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' ∗
    osSharedInv (L := atCtxD L) R ∗ osSharedInv (L := atCtxD L') R ∗
    osCallPerm (L := atCtxD L') (callKey R dd) 1 ∗ osInv (L := atCtxD L') ∗ osAboveInv (L := atCtxD L') ∗
    (∃ jd, ⌜(dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R dd (DFrac.own 1) jd) ∗
    [∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except [])))

/-- **The data root's rights at `L'`** (`dataRootU`), from the glue's (`dataInU`'s) and the rest crash's (the root's
call permission back, or the durable spine at the root). -/
theorem dataRootU_of (L' : GooseLocalGS GF) (c : DataNU) (R : Roots) (hR : RootsOk R) :
    ⊢ osInv (L := atCtxD L') -∗ osAboveInv (L := atCtxD L') -∗ osSharedInv (L := atCtxD L') R -∗
      (∃ jd, ⌜(c.dd, jd) ∈ R⌝ ∗ osPathS (L := atCtxD L') R c.dd (DFrac.own 1) jd) -∗
      (osCallPerm (L := atCtxD L') (callKey R c.dd) 1 ∨
        ∃ jd js : Ino, ⌜(c.dd, jd) ∈ R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) -∗
      dataRootU c L' R := by
  iintro #Hos #Hab #Hsi ⟨%jd, %hrd, Hp⟩ Hcs
  iunfold dataRootU
  iframe Hos Hab Hsi
  iexists jd
  iframe Hp
  icases Hcs with (Hc | ⟨%jd', %js, %hrd', #Hsp⟩)
  · ileft; iexact Hc
  have e := roots_root_unique R hR c.dd jd jd' hrd hrd'
  subst e
  iright; iexists js; iexact Hsp

/-- **The data directory at rest crosses a crash** (row D8, `BootRest.restTransfer`'s data part; I-B, I-F, I-N): the
rest `RestDU` of generation `L`, the crash glue's data input at the machine's roots `R` (`dataInU`; `RestDU`'s roots
are `R`, `osSharedInv` agreeing at `L`) and the request-id issue record's crash rest give the rest at `L'`, at the same
abstract state. The file system's configuration (`hfs`) and the data directory's length bound (`hdf`, `DirFits`: the
snapshot files' paths fit) are the deployment's, as `dataAllocU`'s. No later credit. -/
theorem restDU_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : w64 → backend.Data → IProp GF) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    ⊢ RestDU c img L d -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      RestDU c img L' d := by
  iintro HR Hin Hic
  iunfold RestDU at HR
  icases HR with ⟨%hd, ⟨%R0, Hidle, Hroot⟩, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨-, -, #Hsi0, -⟩
  iunfold dataInU at Hin
  icases Hin with ⟨%D, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  imod osSharedInv_roots (L := atCtxD L) R0 ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) R0 R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) R0 (by simp) $$ Hsi' with %hRok
  ihave %hroot : iprop(⌜∃ jd, (c.dd, jd) ∈ R0⌝) $$ [Hpath]
  · icases Hpath with ⟨%jd, %hrd, -⟩; ipureintro; exact ⟨jd, hrd⟩
  obtain ⟨jd0, hrd0⟩ := hroot
  have hsd : config.snapDirOf c.dd = joinPath c.dd [go!"member", go!"snap"] :=
    Robust.snapDirOf_joinPath_root hRok hrd0
  have hcr := dataIdleU_crash (GF := GF) Q L L' D true V' Js (c.toN R0) img d.db hfs hV2 hw hJs hsd
    (snap.pathFits_snapDBPath hdf) hD
  simp only [DataNU.toN_R, DataNU.toN_dd] at hcr
  imod hcr $$ Hr Hsi Hsi' HJs Hos Hcp Hidle with ⟨%D', Hidle', Hcs, -⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  imodintro
  iunfold RestDU
  isplitr; · ipureintro; exact hd
  iframe Hid'
  iexists R0
  iframe Hidle'
  iapply dataRootU_of L' c R0 hRok $$ Hos Hab Hsi' Hpath Hcs


/-- (D6, the body's crash, by arms; WIP) **The store's representation at `d` crosses a crash** into the data directory
at rest at `L'` at an outcome `d'` of `dataCrashC`, with nothing pending, from the store's handles, half of the snapshot
removal counter's authority at 0 (refuting every removal fact of the snapshot directory's invariant) and the glue's
pieces. Arms: `first` (the dataDirs rows: `Robust.dataBody_crash_first`'s port; the spine arm `dataFirstLeftU`: the
½ claims' `touchAllU` give the probes' kinds, then `dataIdleU_crash3W` with the snapshot directory's invariant crossing
raw, `snapDir_crashRaw_at`), `opened` (`dataBody_crash_opened`: the record's crash), `moved` (`dataBody_crash_moved`:
the commit invariant's crash, `KBu` giving `bootStageB` of the backend left). -/
theorem dataRestU_crash (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (D Js : List Ino) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF)
    (g : DataGU) (d : DA)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hV2 : V'.2 = []) (hw : TreeWf g.R V'.now)
    (hJs : ∀ jd, (c.dd, jd) ∈ g.R → ∀ j, WalFs.TDesc V'.now jd j → j ∈ Js)
    (hD : ∀ jd, (c.dd, jd) ∈ g.R → ∀ i ∈ D, ∀ j b, WalFs.TDesc V'.now jd j → V'.now.entry j b ≠ some (.file i)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ crashRest Q (gooseOsGS (L := atCtxD L)) (gooseOsGS (L := atCtxD L')) D true V' -∗
      crashed (hC := (atCtxD L).goose_crashGS) -∗ osSharedInv (L := atCtxD L') g.R -∗
      ([∗list] j ∈ Js, osNames (L := atCtxD L') j (.except []) (DFrac.own 1) (namesOf V' j (.except []))) -∗
      osInv (L := atCtxD L') -∗ osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 -∗ £ 2 -∗
      dataHU c img g -∗ dataRestU c img g d ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC d d' ∧ d'.pend = .none ∧ dataAbsOkU d⌝ ∗ dataIdleU L' (c.toN g.R) img d'.db ∗
        (osCallPerm (L := atCtxD L') (callKey g.R c.dd) 1 ∨
          ∃ jd js : Ino, ⌜(c.dd, jd) ∈ g.R⌝ ∗ osSpineDur (hG := ⟨G, atCtxD L'⟩) jd [go!"member", go!"snap"] js) := by
  sorry

/-- **The data store's crash core** (row D6, `dataU.crashCore`; I-B, I-F, I-S, I-N): the store's persistent part, its
pre-handover token (which closes the store's invariant on its crashed side), the client's share of the abstract state
at `dd`, the generation's crash, the crash glue's data input at the machine's roots (`dataInU`, `walU_crashGlue`'s
`dataIn`) and the request-id issue record's crash rest give the data directory at rest at `L'` at a crash outcome `d'`
(`dataCrashC`: images kept, no rename, every backend left a boot stage or `dd`'s). Two later credits: the handles'
registry (the snapshot directory's handle) and the snapshot directory's invariant. -/
theorem dataU_crashCore (Q : OsState → OsState → Prop) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU) (img : w64 → backend.Data → IProp GF) (γd : GName) (q : Qp)
    (dd : DA) (R : Roots) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataInvU c img γd -∗ PreDU L γd -∗ dataAbsU γd q dd -∗ £ 2 -∗ crashed (hC := (atCtxD L).goose_crashGS) -∗
      dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashC dd d'⌝ ∗ RestDU c img L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hinv Hpre Hda Hlc #Hcr Hin Hic
  iunfold dataInvU at Hinv
  icases Hinv with ⟨%g, %hg, #Hs⟩
  iunfold dataStoreInvU at Hs
  icases Hs with ⟨#Hi, #HH, #Hid, %hne⟩
  iunfold PreDU at Hpre
  icases Hpre with ⟨%g', %hg', Htok⟩
  obtain rfl : g = g' := gnAt_agree hg hg'
  iinv Hi with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepU at Hrep
  icases Hrep with ⟨%d0, Hw, Hrest⟩
  ihave %e := dataAbsU_agree γd _ _ _ _ $$ Hda Hw
  subst e
  -- the roots
  iunfold dataInU at Hin
  icases Hin with ⟨%D, %Js, ⟨%hV2, %hw, %hJs, %hD⟩, Hr, #Hsi, #Hsi', Hcp, #Hos, #Hab, Hpath, HJs⟩
  ihave #Hsi0 : iprop(osSharedInv (L := atCtxD L) g.R) $$ []
  · iunfold dataHU at HH; icases HH with ⟨-, -, #H, -⟩; iexact H
  imod osSharedInv_roots (L := atCtxD L) g.R ⊤ (by simp) $$ Hsi0 with Hr0
  imod osSharedInv_roots (L := atCtxD L) R ⊤ (by simp) $$ Hsi with Hr1
  ihave %eR := osRoots_agree (L := atCtxD L) g.R R $$ Hr0 Hr1
  subst eR
  imod osSharedInv_rootsOk (L := atCtxD L') (E := ⊤) g.R (by simp) $$ Hsi' with %hRok
  imod dataRestU_crash Q hQ L L' D Js V' c img g dd hfs hdf hV2 hw hJs hD $$ Hr Hcr Hsi' HJs Hos Hcp Hlc HH Hrest
    with ⟨%d', ⟨%hcr, %hpend, %hok⟩, Hidle', Hcs⟩
  imod idPfxInv_crash (atCtxD L) (atCtxD L') (semL := sem) (semL' := sem) c.gen c.pfx $$ Hid Hic with #Hid'
  -- `RestDU`'s pure part: the store's facts on `dd` and the crash relation
  imodintro
  iexists d'
  isplitr; · ipureintro; exact hcr
  iunfold RestDU
  isplitr
  · ipureintro
    obtain ⟨hs, hr, hb⟩ := hcr
    obtain ⟨hbo, hs0, -⟩ := hok
    refine ⟨hpend, by rw [hs]; exact hs0, hr, fun D0 hD0 => ?_⟩
    rcases hb D0 (.inl hD0) with h | h
    · exact h
    · exact hbo D0 h
  iframe Hid'
  iexists g.R
  iframe Hidle'
  iapply dataRootU_of L' c g.R hRok $$ Hos Hab Hsi' Hpath Hcs
end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
