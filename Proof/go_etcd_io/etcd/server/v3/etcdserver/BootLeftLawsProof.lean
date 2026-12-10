/- Lean-first (no Rocq counterpart).

**The leftovers' laws proved** (#85 route A, step A2, 2026-12-10): `bootLeft.touchData.law` (`BootLeftLaws.lean`, the
twin of `bootFs.touchData.law` over `wal.bootResLeftD`) from `fileutil.TouchDirAll.spec`'s `.dir` case at every
file-extension instance, as `bootFs.touchData_law_holds` (`BootFsLaws.lean`) proves the plain one: the data directory
is a root of the WAL area's roots, its spine, its root's call permission and its whole claim held, so `TouchDirAll`
runs on it with half the claim, lending itself the other half (`osNamesLend_own`); a leftover probe file `.touch`
(`touchLeft`'s second case) is what the spec's `.dir` case takes (`WalFs.tmpEnt`); on success `.touch` names nothing
and no other name changed, so `dataLeft` holds again (the member directory's claim, held beside, untouched).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAllLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`TouchDirAll(lg, cfg.DataDir)` on the data directory's leftovers** (`dataAreaLeftA`, at any `blank`): an error,
or the leftovers again. -/
theorem bootLeft.touchData_area
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (lg : Loc) (a : WalA GF) (blank : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        dataAreaLeftA a cfg.DataDir' blank }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ dataAreaLeftA a cfg.DataDir' blank }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hd⟩ HΦ
  iunfold dataAreaLeftA at Hd
  icases Hd with ⟨%j, %h, %hp, Hd⟩
  obtain ⟨hdR, hdr, hcl, hlen⟩ := hp
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨#Hos, #Hsh, #Hab, Hp, Hperm, Hn, Hleft⟩
  iunfold dataLeft at Hleft
  icases Hleft with ⟨%hnames, Htl, Hmem⟩
  -- the leftover probe is what the `.dir` case takes
  ihave Htmp : WalFs.tmpEnt (GF := GF) (h.cur !! go!".touch") $$ [Htl]
  · iunfold touchLeft at Htl
    icases Htl with (%hn | ⟨%i, %hi, Hf⟩)
    · rw [hn]; unfold WalFs.tmpEnt; iempintro
    · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
  icases (Fs.osNames_join j (.except []) _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) j (.except []) (1 : Qp).half (touchOk j)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg a.R cfg.DataDir' (.dir j 0) (DFrac.own 1) 1 (.except []) (1 : Qp).half (1 : Qp).half h
    (fun h' => Fs.osNames j (.except []) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) (by omega)
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [Hp Hperm Hq Hr Htmp]
  · iframe; iframe #
  iintro %err ⟨#Hfe, Hp, Hperm, %hT', Hq, Hr, -, %hTn', -⟩
  cases err with
  | ok e =>
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    ihave HM := (Fs.osNames_join j _ _ _ hT' (Qp.half_add_half 1)).1 $$ [Hq Hr]
    · iframe
    have ht : hT'.cur !! go!".touch" = none := hTn'.1 rfl
    have hcur : ∀ c, c ≠ go!".touch" → hT'.cur !! c = h.cur !! c := hTn'.2
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iunfold dataAreaLeftA
    iexists j, hT'
    isplitr
    · ipureintro; exact ⟨hdR, hdr, hcl, hlen⟩
    iframe Hos Hsh Hab Hp Hperm HM
    iunfold dataLeft
    isplitr
    · ipureintro
      intro b hb
      by_cases hc : b = go!".touch"
      · subst hc; simp
      · rw [hcur b hc] at hb; exact hnames b hb
    isplitr
    · iunfold touchLeft; ileft; ipureintro; exact ht
    rw [hcur go!"member" (by decide)]
    iexact Hmem

/-- (bdT0, F12 (D1) dfix) **`TouchDirAll(lg, cfg.DataDir)` on (D)'s data side, `db`'s file `P`**
(`bootLeft.dataAreaLeftAP`; `bootLeft.touchData_area`'s proof): an error, or the data side again. -/
theorem bootLeft.touchData_areaP
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (lg : Loc) (a : WalA GF) (P : Fs.Ino → IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        bootLeft.dataAreaLeftAP P a cfg.DataDir' }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ bootLeft.dataAreaLeftAP P a cfg.DataDir' }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hd⟩ HΦ
  iunfold bootLeft.dataAreaLeftAP at Hd
  icases Hd with ⟨%j, %h, %hp, Hd⟩
  obtain ⟨hdR, hdr, hcl, hlen⟩ := hp
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨#Hos, #Hsh, #Hab, Hp, Hperm, Hn, Hleft⟩
  iunfold bootLeft.dataLeftP at Hleft
  icases Hleft with ⟨%hnames, Htl, Hmem⟩
  -- the leftover probe is what the `.dir` case takes
  ihave Htmp : WalFs.tmpEnt (GF := GF) (h.cur !! go!".touch") $$ [Htl]
  · iunfold touchLeft at Htl
    icases Htl with (%hn | ⟨%i, %hi, Hf⟩)
    · rw [hn]; unfold WalFs.tmpEnt; iempintro
    · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
  icases (Fs.osNames_join j (.except []) _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) j (.except []) (1 : Qp).half (touchOk j)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg a.R cfg.DataDir' (.dir j 0) (DFrac.own 1) 1 (.except []) (1 : Qp).half (1 : Qp).half h
    (fun h' => Fs.osNames j (.except []) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) (by omega)
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [Hp Hperm Hq Hr Htmp]
  · iframe; iframe #
  iintro %err ⟨#Hfe, Hp, Hperm, %hT', Hq, Hr, -, %hTn', -⟩
  cases err with
  | ok e =>
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    ihave HM := (Fs.osNames_join j _ _ _ hT' (Qp.half_add_half 1)).1 $$ [Hq Hr]
    · iframe
    have ht : hT'.cur !! go!".touch" = none := hTn'.1 rfl
    have hcur : ∀ c, c ≠ go!".touch" → hT'.cur !! c = h.cur !! c := hTn'.2
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iunfold bootLeft.dataAreaLeftAP
    iexists j, hT'
    isplitr
    · ipureintro; exact ⟨hdR, hdr, hcl, hlen⟩
    iframe Hos Hsh Hab Hp Hperm HM
    iunfold bootLeft.dataLeftP
    isplitr
    · ipureintro
      intro b hb
      by_cases hc : b = go!".touch"
      · subst hc; simp
      · rw [hcur b hc] at hb; exact hnames b hb
    isplitr
    · iunfold touchLeft; ileft; ipureintro; exact ht
    rw [hcur go!"member" (by decide)]
    iexact Hmem

/-- **`TouchDirAll(lg, cfg.DataDir)` on a case's data side** (`bootLeft.dataSideC`): an error, or the data side again. -/
theorem bootLeft.touchData_side
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (lg : Loc) (cl : Cluster) (c : bootLeft.LCase)
    (a : WalA GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        bootLeft.dataSideC cl c a cfg.DataDir' }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #cfg.DataDir'))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨ ⌜err = interface.nil⌝ ∗ bootLeft.dataSideC cl c a cfg.DataDir' }} := by
  cases c
  · exact bootLeft.touchData_area hT cfg lg a false
  · exact bootLeft.touchData_area hT cfg lg a true
  · exact bootLeft.touchData_area hT cfg lg a false
  · exact bootLeft.touchData_areaP hT cfg lg a _

/-- **`bootLeft.touchData.law`** (`bootFs.touchData.law`'s twin over the leftovers) from `TouchDirAll.spec`, in each
of `memberAreasLeft`'s cases (`memberAreasLeft_splitD`; the WAL side framed). -/
theorem bootLeft.touchData_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) :
    bootLeft.touchData.law (GF := GF) := by
  intro cfg cl lg
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  iunfold wal.bootResLeftD at Hb
  icases Hb with ⟨%hw, Hma⟩
  icases (memberAreasLeft_splitD cl cfg.DataDir') $$ Hma with ⟨%a, %c, Hw, Hd⟩
  wp_apply (bootLeft.touchData_side hT cfg lg cl c a) $$ [Hd] as %err Hr
  · iframe Hd; iframe #
  iapply HΦ
  icases Hr with (H | ⟨%he, Hd⟩)
  · ileft; iexact H
  iright
  isplitr
  · ipureintro; exact he
  iunfold wal.bootResLeftD
  isplitr
  · ipureintro; exact hw
  iapply (memberAreasLeft_join cl a c cfg.DataDir')
  iframe Hw Hd

end laws

end EtcdGrove
end Perennial
