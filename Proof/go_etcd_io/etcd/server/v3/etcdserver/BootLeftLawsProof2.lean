/- Lean-first (no Rocq counterpart).

**The leftovers' WAL-side laws proved at the states of `BootLeftStates.lean`** (#85 route A, 2026-12-10), given the
program's file-extension instances (`bootFs.fsCtx.law`): `wal.Exist` (`bootLeft.walExist_holds`, from
`wal.Exist.spec` at the WAL area's instances), and the conversion of the backend file's side into the open's input
(`bootLeft.sFx_of_dbSide`).

`wal.Exist` in the three cases (`bootstrap.go:77`): (A) no WAL: `false` (the file system does not fail on the WAL
directory, `FsNoErrAt`); (B) a named blank WAL: the view raised to named first (`WalFs.walDirIsI_raiseNamed`, the
generation's token), so `true` (`Exist` answers `false` only on a view `wal.ExistFalseOk` admits); (C) an unnamed
blank WAL: either, `false` keeping the view in `bootLeft.walPartU`. On `false` the case is (A) or (C), whose backend
file is a leftover from before `wal.Create` (`dbLeft … false`), a first start's pre-image or an interrupted `init`'s.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftStates
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NamedRaise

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

/-- A WAL whose view is named is not one `Exist` may answer `false` on. -/
theorem bootLeft.notEFO_named {d : WalDur} (h : d.named = true) : ¬ wal.ExistFalseOk (some d) := by
  rintro (h0 | ⟨d', hd', -, hn⟩)
  · cases h0
  · cases hd'
    rw [h] at hn
    cases hn

/-- **The area's call permission whole from its two halves** (on the area root and on the WAL directory `a.r/wal`,
one key: `osPathS_callKey`). -/
theorem bootLeft.permJoin (a : WalA GF) (hia : WalFs.InArea a.r a.dir go!"wal") (qp : DFrac) :
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osPathS (L := hG.goose_localGS) a.R a.r qp a.jr ∗
       Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half ∗
       Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.dir) (1 : Qp).half)) ⊢
    (letI := a.ext; letI := a.semOk; letI := a.has
     iprop(Fs.osPathS (L := hG.goose_localGS) a.R a.r qp a.jr ∗
       Fs.osCallPerm (L := hG.goose_localGS) (Fs.callKey a.R a.r) 1)) := by
  letI := a.ext; letI := a.semOk; letI := a.has
  iintro ⟨Hp, Hc, Hc2⟩
  icases Fs.osPathS_callKey (L := hG.goose_localGS) _ _ _ _ $$ Hp with ⟨Hp, %hkc⟩
  have hk : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  iframe Hp
  ihave Hc2 := Fs.osCallPerm_congr (L := hG.goose_localGS) _ hk $$ Hc2
  iapply (Fs.osCallPerm_halves (L := hG.goose_localGS) _ 1).2
  iframe Hc Hc2

/-- `walSrvHist` is empty only of the empty history. -/
theorem bootLeft.hist_nil {H : List (WalOpG WalEnt)} (h : walSrvHist H = []) : H = [] := by
  simpa [walSrvHist] using h

/-- **`wal.Exist(dir)` on the fresh area's pieces and a view owned at the incarnation `i`**: the pieces and the view
back, `false` only on a view `wal.ExistFalseOk` admits, and `false` on no WAL. -/
theorem bootLeft.exist_view
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (a : WalA GF) (dir : GoString) (i : Nat) (o : Option WalDur) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walDirIsI a.dir i o) }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #dir))
    {{ (b : Bool), RET #b; walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walDirIsI a.dir i o) ∗
        ⌜(b = false → wal.ExistFalseOk o) ∧ (o = none → b = false)⌝ }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hk, Hd⟩ HΦ
  iunfold walAreaFreshAK at Hk
  icases Hk with ⟨%hp, #Hok, #Hdur, Hp, Hres, Hperm, Hu⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := hp
  have hne : @Fs.FsNoErrAt a.ext a.dir :=
    ⟨⟨a.Sio, a.cov, a.sat, a.satL, fun p hp => hp ▸ hpath⟩,
      ⟨by have := a.fits.1; omega, a.fits.2⟩⟩
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  subst hdir
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) o (fun x => x) WalFs.walAuMask $$ Hd
  ihave Hau := wal.Exist.au_nc a.dir i _ $$ Hau
  wp_apply (hE a.R a.jr a.r a.dir go!"wal" 1
      (fun o' => iprop(⌜o' = o⌝ ∗ WalFs.walDirIsI a.dir i o)) i hin hnm)
    $$ [Hp Hres Hperm Hu Hau] as %b ⟨Hp, Hres, Hperm, Hu, %o', ⟨%ho, Hd⟩, %hb, %hf⟩
  · iframe; iframe #
  subst ho
  iapply HΦ
  iframe Hd
  isplitl
  · iunfold walAreaFreshAK
    iframe Hok Hdur Hp Hres Hperm Hu
    ipureintro; exact ⟨rfl, hin, hcl, hpath⟩
  · ipureintro; exact ⟨hb, fun h => hf h hne⟩

/-- **The backend file's side, before `wal.Create`, is an open's input** (given the program's instances): no file
(the empty pre-image), a database file holding a pre-image (`dbLeft`'s third arm at `blank = false`), or an
interrupted `init`'s leftover (its first two arms, `bootLeft.dbInitAt`). -/
theorem bootLeft.sFx_of_dbSide (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (hd : Fs.DirFits cfg.DataDir') :
    (letI := a.ext; letI := a.semOk; letI := a.has; bootLeft.dbSideF (config.snapDirOf cfg.DataDir') false) ⊢
      ∃ k, bootLeft.sFx (GF := GF) cfg k := by
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  letI := a.ext; letI := a.semOk; letI := a.has
  have hok := bootSnap.snapNames_ok hd go!"db" (by simp [snap.snapDirNames])
  unfold bootLeft.dbSideF
  iintro ⟨%R, %dq, %j, %qc, %h, #Hinv, #Hsh, Hp, Hcp, Hn, Hdb⟩
  icases Hdb with (%hn | ⟨%i, %hi, Hl⟩)
  · iexists (some ∅)
    unfold bootLeft.sFx
    isplitl
    · simp only [backend.fileHolds, backend.onFs_some hfs]
      unfold backend.fileHoldsF bbolt.nameHolds
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      isplitr
      · ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hok.2⟩
      iright; ipureintro; exact ⟨hn, rfl⟩
    · ipureintro; exact Or.inl rfl
  iunfold dbLeft at Hl
  icases Hl with (⟨%hb, %m, %bs, Hm, Hbs, %hmb⟩ | Hc | ⟨%D, Hf, %hD⟩)
  · iexists none
    unfold bootLeft.sFx bootLeft.dbInitAt
    rw [backend.onFs_some hfs]
    iexists i
    isplitl [Hp Hcp Hn]
    · unfold backend.nameAtF
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hi, hok.2⟩
    unfold bootLeft.dbInitArms
    ileft
    iexists m, bs
    iframe Hm Hbs
    ipureintro; exact hmb
  · iexists none
    unfold bootLeft.sFx bootLeft.dbInitAt
    rw [backend.onFs_some hfs]
    iexists i
    isplitl [Hp Hcp Hn]
    · unfold backend.nameAtF
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hi, hok.2⟩
    unfold bootLeft.dbInitArms
    iright
    iexact Hc
  · iexists (some D)
    unfold bootLeft.sFx
    isplitl
    · simp only [backend.fileHolds, backend.onFs_some hfs]
      unfold backend.fileHoldsF bbolt.nameHolds
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      isplitr
      · ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hok.2⟩
      ileft
      iexists i
      isplitr
      · ipureintro; exact hi
      iapply bbolt.fileHoldsMDur_holds $$ Hf
    · ipureintro
      rcases hD with h0 | h0
      · cases h0
      · exact h0

/-- **The WAL area in each case as the fresh area's pieces, the crash token and a view** (the blank WAL's facts
kept): (A) no WAL; (B), (C) a clean blank WAL at its incarnation, and in (B) its name durable. -/
theorem bootLeft.walSide_blank (a : WalA GF) (dir : GoString) :
    walAreaBlankA a dir ⊢ walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walCrashTok ∗ ∃ (i : Nat) (d : WalDur), WalFs.walDirIsI a.dir i (some d) ∗
        ⌜d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i ∗ WalFs.walNamed a.dir i)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaBlankA at Ha
  icases Ha with ⟨%hp, ⟨#Ho, #Hdd, Hp, Hr, Hc, Hct⟩, %id, %cid, Hf⟩
  iunfold walFilesRC at Hf
  icases Hf with ⟨%i, %d, Hdisk, #Hn, Hu, Hc2, %hf, #Hcl⟩
  icases bootLeft.permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · iunfold walAreaFreshAK
    iframe Ho Hdd Hp Hr Hc Hu
    ipureintro; exact hp
  iframe Hct
  iexists i, d
  iunfold WalFs.walDiskAtI at Hdisk
  iframe Hdisk Hcl Hn
  ipureintro; exact ⟨bootLeft.hist_nil hf.1.1, hf.2.1, hf.2.2⟩

/-- (C) as `bootLeft.walSide_blank`, without the name's durability. -/
theorem bootLeft.walSide_unnamed (a : WalA GF) (dir : GoString) :
    walAreaUnnamedA a dir ⊢ walAreaFreshAK a dir ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walCrashTok ∗ ∃ (i : Nat) (d : WalDur), WalFs.walDirIsI a.dir i (some d) ∗
        ⌜d.H = [] ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walCleanI a.dir i)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  iunfold walAreaUnnamedA at Ha
  icases Ha with ⟨%hp, ⟨#Ho, #Hdd, Hp, Hr, Hc, Hct⟩, %id, %cid, %i, %d, Hdisk, Hu, Hc2, %hf, #Hcl⟩
  icases bootLeft.permJoin a hp.2.1 _ $$ [Hp Hc Hc2] with ⟨Hp, Hc⟩
  · iframe Hp Hc Hc2
  isplitl [Hp Hr Hc Hu]
  · iunfold walAreaFreshAK
    iframe Ho Hdd Hp Hr Hc Hu
    ipureintro; exact hp
  iframe Hct
  iexists i, d
  iunfold WalFs.walDiskAtI at Hdisk
  iframe Hdisk Hcl
  ipureintro; exact ⟨bootLeft.hist_nil hf.1.1, hf.2.1, hf.2.2⟩

/-- **`bootLeft.walExist.law` at the states** (see the file header), in cases (A), (B), (C); case (D)'s is
`bootLeft.walExistL_holds` (`BootLeftTornD.lean`), at its own `true` state. -/
theorem bootLeft.walExist_holds
    (hE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Exist.spec (GF := GF) walCodec walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hd : Fs.DirFits cfg.DataDir') (p : bootLeft.Ix GF)
    (hc : p.2 ≠ .tornD) :
    bootLeft.walExist.law cfg (bootLeft.sFw cfg p) (bootLeft.sFx0 cfg p) (bootLeft.sFx cfg) (bootLeft.sFt cfg p) := by
  obtain ⟨a, c⟩ := p
  iintro %Φ ⟨#Hpkg, Hw, Hx⟩ HΦ
  iunfold bootLeft.sFw at Hw
  icases Hw with ⟨%hw, %hgeo, Hs⟩
  rw [hw]
  cases c with
  | fresh =>
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    simp only [bootLeft.walSideC]
    icases (walAreaFreshA_iffK a _).1 $$ Hs with ⟨Hk, Hct, Hab⟩
    iunfold WalFs.walAbsent at Hab
    icases (WalFs.walDirIs_inc a.dir none).1 $$ Hab with ⟨%i, Hab⟩
    wp_apply (bootLeft.exist_view hE a _ i none) $$ [Hk Hab] as %b ⟨Hk, Hab, %hb⟩
    · iframe Hk Hab; try iframe #
    have hb0 : b = false := hb.2 rfl
    subst hb0
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    isplitl [Hk Hct Hab]
    · iunfold bootLeft.walPartU
      isplitr
      · ipureintro; exact hw
      iexists a
      iframe Hk Hct
      isplitl
      · iexists i, none
        iframe Hab
        ipureintro; exact Or.inl rfl
      · ipureintro; exact hgeo
    simp only [bootLeft.sFx0, bootLeft.LCase.isBlank]
    iapply bootLeft.sFx_of_dbSide hC cfg a hd
    iexact Hx
  | unnamed =>
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    simp only [bootLeft.walSideC]
    icases bootLeft.walSide_unnamed a _ $$ Hs with ⟨Hk, Hct, %i, %d, Hdi, %hdf, #Hcl⟩
    wp_apply (bootLeft.exist_view hE a _ i (some d)) $$ [Hk Hdi] as %b ⟨Hk, Hdi, %hb⟩
    · iframe Hk Hdi; try iframe #
    iapply HΦ
    cases b with
    | false =>
      ileft
      isplitr
      · ipureintro; rfl
      isplitl [Hk Hct Hdi]
      · iunfold bootLeft.walPartU
        isplitr
        · ipureintro; exact hw
        iexists a
        iframe Hk Hct
        isplitl
        · iexists i, (some d)
          iframe Hdi
          ipureintro; exact hb.1 rfl
        · ipureintro; exact hgeo
      simp only [bootLeft.sFx0, bootLeft.LCase.isBlank]
      iapply bootLeft.sFx_of_dbSide hC cfg a hd
      iexact Hx
    | true =>
      iright
      isplitr
      · ipureintro; rfl
      iunfold bootLeft.sFt
      iframe Hx
      isplitl [Hk Hct]
      · iunfold bootLeft.walRest
        iframe Hk Hct
        ipureintro; exact ⟨hw, hgeo⟩
      iunfold bootLeft.walBlankV
      iexists i, d
      iframe Hdi Hcl
      ipureintro; exact hdf
  | blank =>
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    simp only [bootLeft.walSideC]
    icases bootLeft.walSide_blank a _ $$ Hs with ⟨Hk, Hct, %i, %d, Hdi, %hdf, #Hcl, #Hn⟩
    -- the view raised to named (the generation's token, the WAL invariant of the area)
    ihave #Hok : WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r $$ [Hk]
    · iunfold walAreaFreshAK at Hk
      icases Hk with ⟨-, #Hok, -⟩
      iexact Hok
    iapply (wp_notCrashed_acc _ _ rfl)
    iintro Hnc
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hinv, -⟩
    imod WalFs.walDirIsI_raiseNamed (L := hG.goose_localGS) walCodec walSrvMr a.R a.jr a.r ⊤
      (fun _ _ => CoPset.mem_full) a.dir i d $$ Hinv Hnc Hn Hdi with ⟨Hnc, Hdi⟩
    imodintro
    iframe Hnc
    wp_apply (bootLeft.exist_view hE a _ i (some { d with named := true })) $$ [Hk Hdi] as %b ⟨Hk, Hdi, %hb⟩
    · iframe Hk Hdi; try iframe #
    have hbt : b = true := by
      cases b with
      | true => rfl
      | false => exact absurd (hb.1 rfl) (bootLeft.notEFO_named rfl)
    subst hbt
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iunfold bootLeft.sFt
    iframe Hx
    isplitl [Hk Hct]
    · iunfold bootLeft.walRest
      iframe Hk Hct
      ipureintro; exact ⟨hw, hgeo⟩
    iunfold bootLeft.walBlankV
    iexists i, { d with named := true }
    iframe Hdi Hcl
    ipureintro; exact hdf
  | tornD => exact (hc rfl).elim

end laws

end EtcdGrove
end Perennial
