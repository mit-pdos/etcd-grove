/- Lean-first (no Rocq counterpart).

**`bootLeft.touchMS.law` proved** (#85 route A, 2026-12-10): `TouchDirAll(lg, cfg.MemberDir())` (`bootstrap.go:68`) on
a first start's leftovers (`wal.bootResLeftD`), giving the WAL side as it was (`bootLeft.sFw`) and the data directory
with its member directory (`bootLeft.sFsn`, `BootLeftStates.lean`), from `fileutil.TouchDirAll.spec` at the WAL area's
file-extension instances. Go (`client/pkg/fileutil/fileutil.go:49-85`):

* `member` absent (`dataLeft`'s first case, only before `wal.Create`): `MkdirAll` makes it, the parent synced, the
  probe written and removed in the new, empty directory: the spec's `.absent` arm, the data directory's claim on
  `member` lent by the caller itself (`osNamesLendMk_own`), as `bootFs.touchMember_law_holds` (`BootFsMemberLaws.lean`);
  the claim on `member` then merged back with the rest of the data directory's (`osNames_mergeAt`);
* `member` present (a directory with `memberLeft`): its mode checked, its parent synced, `member/.touch` written
  (truncating a leftover probe) and removed: the spec's `.dir` arm on the member directory, as `bootLeft.touchData_area`
  (`BootLeftLawsProof.lean`) on the data directory, the spine extended to `member` (`osPathS_child`) and taken apart
  after (`osPathS_unchild`), the data directory's spine taken afresh from its root (`osPathS_root`).

The program's file-extension instances (`bootFs.fsCtx.law`) are not needed: the states are at the area's. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The current entries of a claim merged at `x` (`osNames_mergeAt`'s post): `x`'s from the claim on `x`, the
others' from the claim on the rest. -/
theorem bootLeft.mergeAt_cur {hn h1 h2 : Fs.NamesH} {j : Fs.Ino} {x : GoString}
    (h1e : hn.restrict j (.only [x]) = h1) (h2e : hn.restrict j (.except [x]) = h2) :
    hn.cur !! x = h1.cur !! x ∧ ∀ b, b ≠ x → hn.cur !! b = h2.cur !! b := by
  constructor
  · rw [← h1e]
    show _ = Fs.restrictN _ hn.cur !! x
    rw [Fs.restrictN_lookup _ _ _ (by simp [Fs.NameSet.Mem])]
  · intro b hb
    rw [← h2e]
    show _ = Fs.restrictN _ hn.cur !! b
    rw [Fs.restrictN_lookup _ _ _ (by simp [Fs.NameSet.Mem, hb])]

/-- A restriction's current entry at one of its names is the claim's. -/
theorem bootLeft.restrict_cur {h : Fs.NamesH} {j : Fs.Ino} {M : Fs.NameSet} {b : GoString} (hb : M.Mem b) :
    (h.restrict j M).cur !! b = h.cur !! b := by
  show Fs.restrictN _ h.cur !! b = _
  rw [Fs.restrictN_lookup _ _ _ hb]

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

section inst
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- `touchLeft` depends only on the probe's entry. -/
theorem bootLeft.touchLeft_congr {h1 h2 : Fs.NamesH} (he : h1.cur !! go!".touch" = h2.cur !! go!".touch") :
    touchLeft (GF := GF) h2 ⊢ touchLeft h1 := by
  unfold touchLeft
  rw [he]
  exact .rfl

end inst

/-- **`TouchDirAll(lg, cfg.MemberDir())` on the data directory's leftovers** (`dataAreaLeftA`, at any `blank`): an
error, or the data directory with its member directory (`bootLeft.dataMemA`), the data directory a root of the area's
roots other than the area's own. -/
theorem bootLeft.touchMember_area
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (lg : Loc) (a : WalA GF) (blank : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk lg ∗
        dataAreaLeftA a cfg.DataDir' blank }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #lg))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err;
        ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∨
        ⌜err = interface.nil⌝ ∗ ⌜∃ jd, (cfg.DataDir', jd) ∈ a.R ∧ cfg.DataDir' ≠ a.r⌝ ∗
          bootLeft.dataMemA a cfg.DataDir' blank }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hd⟩ HΦ
  iunfold dataAreaLeftA at Hd
  icases Hd with ⟨%jd, %h, %hp, Hd⟩
  obtain ⟨hdR, hdr, hcl, hlen⟩ := hp
  letI := a.ext; letI := a.semOk; letI := a.has
  icases Hd with ⟨#Hos, #Hsh, #Hab, Hp, Hperm, Hn, Hleft⟩
  iunfold dataLeft at Hleft
  icases Hleft with ⟨%hnames, Htl, Hmem⟩
  have hmch := bootSnap.memberDir_child hcl
  have hmlen : (Fs.child cfg.DataDir' go!"member").length < 2 ^ 60 := by
    simp [Fs.child, slashB]; omega
  rw [hmch]
  imod Fs.osNames_splitAt a.R jd go!"member" h CoPset.subseteq_top $$ Hsh Hn with ⟨Hm, Hrest⟩
  icases Hmem with (%hnone | ⟨%jm, %hm, %hjm, Hnm, Hml⟩)
  · -- `member` absent: made (`.absent`), the call lent the claim on it by the caller itself
    obtain ⟨hmn, hbl⟩ := hnone
    subst hbl
    imod Fs.osNames_restrictCur a.R jd (.only [go!"member"]) _ _ CoPset.subseteq_top $$ Hsh Hm with ⟨Hm, %hrc⟩
    icases (Fs.osNames_join jd _ _ _ _ (Qp.half_add_half 1)).2 $$ Hm with ⟨Hmq, Hmr⟩
    ihave #HLm := osNamesLendMk_own (GF := GF) jd (.only [go!"member"]) (1 : Qp).half go!"member"
      (by simp [Fs.NameSet.Mem])
    have hT1 := hT lg a.R (Fs.child cfg.DataDir' go!"member") (.absent jd cfg.DataDir' go!"member")
      (DFrac.own 1) 1 (.only [go!"member"]) (1 : Qp).half (1 : Qp).half (h.restrict jd (.only [go!"member"]))
      (fun h' => iprop(Fs.osNames jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' ∗
        ⌜Fs.restrictN (.only [go!"member"]) h'.cur = h'.cur⌝))
      (fun J hJ => Fs.osNames J (.except []) (DFrac.own (1 : Qp).half) hJ)
      hmlen (Qp.half_add_half 1)
      ⟨rfl, bootFs.nameOk_member, rfl,
        by rw [bootLeft.restrict_cur (by simp [Fs.NameSet.Mem])]; exact hmn, 1, rfl⟩
    simp only [TouchAt.ino, TouchAt.base] at hT1
    iapply wp_fupd
    wp_apply hT1 $$ [Hp Hperm Hmq Hmr] as %err ⟨#Hfe, Hp, Hperm, %h', Hmq, ⟨Hmr, -⟩, Hr⟩
    · iframe Hp Hperm Hmq Hmr; iframe #
      ipureintro; exact hrc
    icases Hr with (⟨%Hne, Hfo, -⟩ | ⟨%Heq, %hJ, %J, %n, ⟨%hJ1, -, -, %hJ3, -⟩, HJq, HJr, -⟩)
    · imodintro
      iapply HΦ
      ileft
      iframe Hfo
      ipureintro; exact Hne
    subst Heq
    ihave Hm := (Fs.osNames_join jd _ _ _ h' (Qp.half_add_half 1)).1 $$ [Hmq Hmr]
    · iframe
    ihave HJ := (Fs.osNames_join J _ _ _ hJ (Qp.half_add_half 1)).1 $$ [HJq HJr]
    · iframe
    imod Fs.osNames_mergeAt a.R jd go!"member" h' _ CoPset.subseteq_top $$ Hsh Hm Hrest
      with ⟨%hn, Hn, %hmrg⟩
    obtain ⟨hcm, hco⟩ := bootLeft.mergeAt_cur hmrg.1 hmrg.2.1
    have hco' : ∀ b, b ≠ go!"member" → hn.cur !! b = h.cur !! b := fun b hb => by
      rw [hco b hb, bootLeft.restrict_cur (by simp [Fs.NameSet.Mem, hb])]
    have hJn : ∀ b, hJ.cur !! b = none := fun b => by rw [hJ3]; rfl
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨jd, hdR, hdr⟩
    iunfold bootLeft.dataMemA
    iunfold bootLeft.dataMemF
    iexists jd, hn, J, hJ
    isplitr
    · ipureintro
      refine ⟨hdR, hdr, hcl, hlen, fun b hb => ?_, by rw [hcm]; exact hJ1, fun b hb => ?_, hJn _⟩
      · by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [hco' b hbm] at hb; exact hnames b hb
      · rw [hJn b] at hb; simp at hb
    iframe Hos Hsh Hab Hp Hperm Hn HJ
    isplitl [Htl]
    · iapply bootLeft.touchLeft_congr (hco' _ (by decide)) $$ Htl
    ileft
    ipureintro
    exact ⟨hJn _, rfl⟩
  -- `member` present: probed (`.dir`), the spine extended to it
  iunfold memberLeft at Hml
  icases Hml with ⟨%hmnames, Hmt, Hsnap⟩
  have hjm1 : (h.restrict jd (.only [go!"member"])).cur !! go!"member" = some (.dir jm) := by
    rw [bootLeft.restrict_cur (by simp [Fs.NameSet.Mem])]; exact hjm
  ihave HpJ := Fs.osPathS_child a.R cfg.DataDir' go!"member" (DFrac.own 1) jd jm _ bootFs.nameOk_member hjm1
    $$ Hp Hm
  imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
  icases Fs.osCallPerm_child a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
  ihave Htmp : WalFs.tmpEnt (GF := GF) (hm.cur !! go!".touch") $$ [Hmt]
  · iunfold touchLeft at Hmt
    icases Hmt with (%hn | ⟨%i, %hi, Hf⟩)
    · rw [hn]; unfold WalFs.tmpEnt; iempintro
    · rw [hi]; unfold WalFs.tmpEnt; iexact Hf
  icases (Fs.osNames_join jm (.except []) _ _ hm (Qp.half_add_half 1)).2 $$ Hnm with ⟨Hq, Hr⟩
  ihave #HL := osNamesLend_own (GF := GF) jm (.except []) (1 : Qp).half (touchOk jm)
  imod (Fs.osLogLb_0 (L := hG.goose_localGS)) with #Hlb0
  have hT1 := hT lg a.R (Fs.child cfg.DataDir' go!"member") (.dir jm 0) (DFrac.own 1) 1 (.except [])
    (1 : Qp).half (1 : Qp).half hm
    (fun h' => Fs.osNames jm (.except []) (DFrac.own (1 : Qp).half) h') (fun _ _ => iprop(emp)) hmlen
    (Qp.half_add_half 1) (by simp [Fs.NameSet.Mem])
  simp only [TouchAt.ino, TouchAt.base] at hT1
  iapply wp_fupd
  wp_apply hT1 $$ [HpJ Hperm Hq Hr Htmp]
  · iframe; iframe #
  iintro %err ⟨#Hfe, HpJ, Hperm, %hm', Hq, Hr, -, %hTn', -⟩
  cases err with
  | ok e =>
    imodintro
    iapply HΦ
    ileft
    isplitr
    · ipureintro; intro hc; cases hc
    iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
  | nil =>
    ihave HM := (Fs.osNames_join jm _ _ _ hm' (Qp.half_add_half 1)).1 $$ [Hq Hr]
    · iframe
    have ht : hm'.cur !! go!".touch" = none := hTn'.1 rfl
    have hcur : ∀ c, c ≠ go!".touch" → hm'.cur !! c = hm.cur !! c := hTn'.2
    icases Fs.osCallPerm_unchild a.R cfg.DataDir' go!"member" _ jd 1 $$ Hpd Hperm with ⟨Hpd, Hperm⟩
    icases Fs.osPathS_unchild a.R cfg.DataDir' go!"member" jd jm 1 1 bootFs.nameOk_member $$ [HpJ Hpd]
      with ⟨%h3, -, Hm3, %hm3⟩
    · iframe
    imod Fs.osNames_mergeAt a.R jd go!"member" h3 _ CoPset.subseteq_top $$ Hsh Hm3 Hrest
      with ⟨%hn, Hn, %hmrg⟩
    imod Fs.osPathS_root a.R cfg.DataDir' jd (DFrac.own 1) hdR CoPset.subseteq_top $$ Hsh with Hpd
    obtain ⟨hcm, hco⟩ := bootLeft.mergeAt_cur hmrg.1 hmrg.2.1
    have hco' : ∀ b, b ≠ go!"member" → hn.cur !! b = h.cur !! b := fun b hb => by
      rw [hco b hb, bootLeft.restrict_cur (by simp [Fs.NameSet.Mem, hb])]
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact ⟨jd, hdR, hdr⟩
    iunfold bootLeft.dataMemA
    iunfold bootLeft.dataMemF
    iexists jd, hn, jm, hm'
    isplitr
    · ipureintro
      refine ⟨hdR, hdr, hcl, hlen, fun b hb => ?_, by rw [hcm]; exact hm3, fun b hb => ?_, ht⟩
      · by_cases hbm : b = go!"member"
        · subst hbm; simp
        · rw [hco' b hbm] at hb; exact hnames b hb
      · by_cases hbt : b = go!".touch"
        · subst hbt; simp
        · rw [hcur b hbt] at hb; exact hmnames b hb
    iframe Hos Hsh Hab Hpd Hperm Hn HM
    isplitl [Htl]
    · iapply bootLeft.touchLeft_congr (hco' _ (by decide)) $$ Htl
    rw [hcur go!"snap" (by decide)]
    iexact Hsnap

/-- **`bootLeft.touchMS.law`** from `TouchDirAll.spec`, in each of `memberAreasLeft`'s three cases (the WAL side
framed; the index the area and the case). -/
theorem bootLeft.touchMS_law_holds
    (hT : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      fileutil.TouchDirAll.spec (GF := GF) (hG := hG)) :
    bootLeft.touchMS.law (GF := GF) (hG := hG) := by
  intro _ cfg lg
  iintro %Φ ⟨#Hpkg, #Hlg, Hb⟩ HΦ
  iunfold wal.bootResLeftD at Hb
  icases Hb with ⟨%hw, Hma⟩
  iunfold memberAreasLeft at Hma
  icases Hma with ⟨%a, Hma⟩
  icases Hma with (⟨Hw, Hd⟩ | ⟨Hw, Hd⟩ | ⟨Hw, Hd⟩)
  · wp_apply (bootLeft.touchMember_area hT cfg lg a false) $$ [Hd] as %err Hr
    · iframe Hd; iframe #
    iapply HΦ
    icases Hr with (H | ⟨%he, %hjd, Hd⟩)
    · ileft; iexact H
    iright
    isplitr
    · ipureintro; exact he
    iexists (a, bootLeft.LCase.fresh)
    simp only [bootLeft.sFw, bootLeft.sFsn, bootLeft.walSideC, bootLeft.LCase.isBlank]
    isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      isplitr
      · ipureintro; exact hjd
      iexact Hw
    iexact Hd
  · wp_apply (bootLeft.touchMember_area hT cfg lg a true) $$ [Hd] as %err Hr
    · iframe Hd; iframe #
    iapply HΦ
    icases Hr with (H | ⟨%he, %hjd, Hd⟩)
    · ileft; iexact H
    iright
    isplitr
    · ipureintro; exact he
    iexists (a, bootLeft.LCase.blank)
    simp only [bootLeft.sFw, bootLeft.sFsn, bootLeft.walSideC, bootLeft.LCase.isBlank]
    isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      isplitr
      · ipureintro; exact hjd
      iexact Hw
    iexact Hd
  · wp_apply (bootLeft.touchMember_area hT cfg lg a false) $$ [Hd] as %err Hr
    · iframe Hd; iframe #
    iapply HΦ
    icases Hr with (H | ⟨%he, %hjd, Hd⟩)
    · ileft; iexact H
    iright
    isplitr
    · ipureintro; exact he
    iexists (a, bootLeft.LCase.unnamed)
    simp only [bootLeft.sFw, bootLeft.sFsn, bootLeft.walSideC, bootLeft.LCase.isBlank]
    isplitl [Hw]
    · isplitr
      · ipureintro; exact hw
      isplitr
      · ipureintro; exact hjd
      iexact Hw
    iexact Hd

end laws

end EtcdGrove
end Perennial
