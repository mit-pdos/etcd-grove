/- Lean-first (no Rocq counterpart).

**The born store's crash at rest before the database exists: arm `U`'s pre-create relation** (v6.1 item 3; Data/K1
step 4 part 2; I-F, I-B). On the fresh path, before the WAL holds a record (`noRecord w'` after the crash), a crash of
the `rest` arm does not go through K1's slice `MOk` (which needs a database: `MOk_bornRestNone` is not justified by it)
but through arm `U`'s crash relation, `dataCrashCU` (the skeleton's `dataCrashPU`, `FreshSpecs.crashU`): the received
images kept, no rename, no provenance, and every backend the crash leaves is one the state held. The removal window
(`removeBackendDurably`, `bootstrap.go:302-320`) is covered explicitly: a crash with the window open leaves the
directory as before (`{d with prov := none}`) or with the unlink durable (`d.removed`), and only then
(`bornRest_crashU`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBase

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

section certs
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (I-S) **A raft-term row without provenance**: at a provenance of at most `0` (arm `U`'s `WDOk` at an unborn WAL),
the provenance disjunct is the stored index `0`. -/
theorem dsRt_unprov (cl : Cluster) (r : Option Nat) (hr : ∀ j, r = some j → j = 0) (D : backend.Data) :
    dsRt (GF := GF) cl r D ⊢ dsRt cl none D := by
  unfold dsRt
  iintro (%h | H | %h)
  · ileft; ipureintro; exact h
  · iright; ileft; iexact H
  · ileft; ipureintro
    have h0 := hr _ h
    word

theorem dbCertP_unprov (γ : SrvRaft) (o : Prop) (r : Option Nat) (hr : ∀ j, r = some j → j = 0) (D : backend.Data) :
    dbCertP (GF := GF) γ o r D ⊢ dbCertP γ o none D := by
  unfold dbCertP
  exact sep_mono .rfl (sep_mono .rfl (dsRt_unprov γ.cl r hr D))

end certs

section rest
open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem dbRowP_unprov (c : DataNU) (o : Prop) (L : GooseLocalGS GF) (hs : NamesH) (d : DA)
    (hr : ∀ j, d.prov = some j → j = 0) :
    dbRowP c o L hs d ⊢ dbRowP c o L hs { d with prov := none } := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  rcases d with ⟨db, pend, snaps, ren, prov⟩
  unfold dbRowP
  dsimp only at hr ⊢
  cases db with
  | none => exact .rfl
  | some D =>
    simp only [orow_some]
    iintro ⟨%i, %hi, Hf, #Hc⟩
    iexists i
    iframe Hf
    isplitr; · ipureintro; exact hi
    iapply dbCertP_unprov c.γ o prov hr D $$ Hc

/-- (I-F) **The directory at rest without provenance** (the fields `RestDBwP` reads otherwise unchanged). -/
theorem restDBwP_unprov (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (o : Prop) (W : Ino × NamesH → Option NamesH → Prop)
    (Rm : w64 → IProp GF) (L : GooseLocalGS GF) (d : DA) (hr : ∀ j, d.prov = some j → j = 0) :
    RestDBwP c img eqD o W Rm L d ⊢ RestDBwP c img eqD o W Rm L { d with prov := none } := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDBwP at H
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  iunfold RestDBwP
  isplitr; · ipureintro; exact hpr
  isplitl [Hl0 Hl1 Hos Hroot]
  · iexists R, jd, hd, om, os, M, E
    isplitr; · ipureintro; exact hf
    iframe Hl0 Hl1 Hroot
    rcases os with _ | s
    · isimp only [orow_none] at Hos
      isimp only [orow_none]
      iexact Hos
    · isimp only [orow_some] at Hos
      isimp only [orow_some]
      icases Hos with ⟨%u, %n, %hW, Hcl, Hsp, Hsc, Hrw, Hdb, Hraw⟩
      iexists u, n
      isplitr; · ipureintro; exact hW
      iframe Hcl Hsp Hsc Hrw Hraw
      iapply dbRowP_unprov c o L s.2 d hr $$ Hdb
  · iexact Hid

/-- **The `rest` arm's crash before the WAL holds a record** (v6.1 item 3; I-F, I-B): beside a crashed WAL `w'` with no
record, at a provenance of at most `0` (arm `U`'s `WDOk`), the directory crosses to `{d with prov := none}`, or, when
`removeBackendDurably`'s window is open (`v ≠ none`) and its unlink survived, to `d.removed`; either way arm `U`'s
pre-create relation `dataCrashCU` holds. No `MOk`: the outcome may hold no database. -/
theorem bornRest_crashU (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (v : Option (Ino × NamesH × NamesH)) (p : Option ProbeW)
    (k : Option LinkW) (sp : Option (Ino × NamesH)) (hd : Bool := false)
    (w' : Robust.WalAbs) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hw' : noRecord w')
    (hr : ∀ j, d.prov = some j → j = 0) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ □ (∀ k, rmLiveB γf WLb k -∗ rmLawW w' d k) -∗
      dataHandB c img L γf WLb g -∗
      dataBodyB c eqD L γf g WLb n d (.rest v p k sp hd) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashCU d d' ∧ (d' = { d with prov := none } ∨ (v ≠ none ∧ d' = d.removed))⌝ ∗
        RestDBw c img eqD w' L' d' ∗
        -- (I-S; WAL lead 88) the floor the rest arm held, for the caller to retire
        (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; iprop(∃ f, floorAuth γf f)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #HL #Hh Hb Hin Hic
  ihave H := bornRest_join c img eqD L γf g WLb n v p d k sp hd $$ [Hb]
  · iframe Hh Hb
  iunfold bornRestF at H
  icases H with ⟨HR, HK⟩
  ihave Hfa : iprop(∃ f, floorAuth γf f) $$ [HK]
  · cases hdb : d.db with
    | none =>
      isimp only [orow_none] at HK
      icases HK with ⟨%f, Ha, -⟩
      iexists f; iexact Ha
    | some D =>
      isimp only [orow_some] at HK
      iunfold dsKBFZ at HK
      icases HK with ⟨-, Hfl⟩
      iunfold bornFloorZ at Hfl
      icases Hfl with ⟨%f, Ha, -⟩
      iexists f; iexact Ha
  icases restDBwP_pr c img eqD (n < 3) (bornWin v n) (rmLiveB γf WLb) L d $$ HR with ⟨HR, %hpr⟩
  ihave #HL2 : □ (∀ k, rmLiveB γf WLb k -∗ rmLawW (GF := GF) w' { d with prov := none } k) $$ []
  · iintro !> %k H
    ihave H := HL $$ %k H
    iapply rmLawW_mono w' d { d with prov := none } (fun _ h => h) k $$ H
  ihave #HL' : □ (∀ k, rmLawW (GF := GF) w' { d with prov := none } k -∗ rmLawW w' d.removed k) $$ []
  · iintro !> %k H
    iapply rmLawW_mono w' { d with prov := none } d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ H
  imod restDBwP_crash Q L L' V' c img eqD (o := n < 3) (o' := noRecord w') (fun _ => hw') (bornWin v n) noWin
      (v ≠ none ∧ n = 0) (fun _ _ h hu => bornWin_open h hu) (fun _ => rfl) (rmLiveB γf WLb)
      (rmLawW w' { d with prov := none }) (rmLawW w' d.removed) d R hfs hdf $$ Himg HL2 HL' HR Hin Hic
      with (HR | ⟨%hW, HR⟩)
  · imodintro
    iexists { d with prov := none }
    isplitr
    · ipureintro; exact ⟨⟨rfl, hpr.2, rfl, fun D hD => .inr hD⟩, .inl rfl⟩
    isplitr [Hfa]
    rotate_left
    · iexact Hfa
    iunfold RestDBw
    iapply restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' { d with prov := none }) L' d hr $$ HR
  · imodintro
    iexists d.removed
    isplitr
    · ipureintro
      refine ⟨⟨rfl, rfl, rfl, fun D hD => ?_⟩, .inr ⟨hW.1.1, rfl⟩⟩
      simp [DA.dbOut, DA.removed] at hD
    iframe Hfa
    iunfold RestDBw
    iexact HR

/-- (I-S, I-W) **A provenance beside a WAL that crashed to no record is at most `0`**: its commit lower bound `WLb j`
(the representation's `optLb`) through the WAL crash's wand gives, at `j > 0`, a synced record of `w`, which survives
the crash (`walSyncedIn_of_pos_crash`) and contradicts `noRecord w'` (what lead 10 named obligation W-pre follows from
the core's existing `WLb` wand). -/
theorem optLb_noRecord (WLb : Nat → IProp GF) {w w' : Robust.WalAbs}
    (hc : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (hw' : noRecord w') (p : Option Nat) :
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      optLb WLb p -∗ ⌜∀ j, p = some j → j = 0⌝ := by
  iintro #Hw #Hp
  cases p with
  | none => ipureintro; intro j h; cases h
  | some j =>
    ihave #Hj := optLb_some WLb j $$ Hp
    ihave %hw := Hw $$ Hj
    ipureintro
    intro j' h
    cases h
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact h0
    · exact absurd (walSyncedIn_of_pos_crash (hw.2 h0) hc) (not_walSyncedIn_of_nil hw')

/-- The removal law reads only the held backend. -/
theorem rmLawW_unprov (w : Robust.WalAbs) (d : DA) :
    rmLawW (GF := GF) w { d with prov := none } = rmLawW w d := rfl

/-- (I-F) **A `ropen`/`run` crash outcome without provenance is arm `U`'s**: `{daRest d Dl D' with prov := none}`, with
`D' ∈ {Dl, Dn}` and both pre-`Create`, is a `dataCrashCU` successor of `d`. -/
theorem dataCrashCU_rest (d : DA) {Dl Dn D' : backend.Data} (hD' : D' = Dl ∨ D' = Dn)
    (hp : preCreateB Dl ∧ preCreateB Dn) : dataCrashCU d { daRest d Dl D' with prov := none } := by
  refine ⟨by simp [daRest], rfl, rfl, fun D hD => .inl ?_⟩
  have hDD : D = D' := by
    rcases hD with h | h
    · simpa [daRest] using h.symm
    · simp [daRest] at h
  subst hDD
  rcases hD' with rfl | rfl
  · exact hp.1
  · exact hp.2

/-- Peek the stage-1 non-pre-`Create` tie from `dataBodyB` in the `ropen` arm. -/
theorem dataBodyB_ropen_stage1 (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA)
    (js0 : Ino) (γo0 γc0 : GName) (odb : Option backend.Data) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataBodyB c eqD L γf g WLb n d (.ropen js0 γo0 γc0 odb) ⊢
      dataBodyB c eqD L γf g WLb n d (.ropen js0 γo0 γc0 odb) ∗
      ⌜n = 1 → ∃ D, d.db = some D ∧ ¬ bkPreImageU D⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hb
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, %R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %D, %M, %E, %γo, %γc, %nl, %hf, Hrest⟩
  isplitl [Hrest]
  · isimp only [dataBodyB]
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i0, hd, hm, hs, D, M, E, γo, γc, nl
    iframe Hrest
    ipureintro; exact hf
  · ipureintro; intro h1
    exact ⟨D, hf.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2 h1⟩

/-- Peek `n ≠ 1` from `dataBodyB` in the `running` arm. -/
theorem dataBodyB_running_ne1 (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (d : DA)
    (x : Option w64) (p : Option (Ino × NamesH)) (u : Nat) (r : GName × Ino × Option Nat × GName) (logged : Bool) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataBodyB c eqD L γf g WLb n d (.running x p u r logged) ⊢
      dataBodyB c eqD L γf g WLb n d (.running x p u r logged) ∗ ⌜n ≠ 1⌝ := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hb
  isimp only [dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, Hrest⟩, Hsn, Hfl⟩
  isplitl [Hrest Hsn Hfl]
  · isimp only [dataBodyB]
    iframe Hsn Hfl
    isplitr; · ipureintro; exact hpr
    iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
    iframe Hrest
    ipureintro; exact hf
  · ipureintro; exact hf.2.2.2.2.2

/-- **The born store's crash law in arm `U`** (Data/K1 step 4, ledger fdcd861410f; v6.1 item 3; I-F, I-B, I-S): beside
a WAL that crashed to no record (`noRecord w'`), with no rename (`armU`'s `ren = none`) and the `Finalize` token
`g.γpf` (the born `preFinU`: `Finalize` has not run), the store crosses the crash to an arm-`U` successor at rest beside
`w'`: either `dataCrashCU d d'` (stage 0, `preCreateB`) or stage 1 (`bh` on a non-pre-`Create` existing backend `D`, with
`dsKBP`'s `Img skelP C' (dataOf D')`). -/
theorem dataStoreB_crashCoreU (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (d : DA) (C : List LogEntry) (w w' : Robust.WalAbs)
    (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (hw' : noRecord w') (hren : d.ren = none) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ (□ ∀ j, WLb j -∗ ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      token g.γpf -∗ skelClb c.γ.cl C -∗ dataStoreB c img eqD L g γd γf WLb -∗ dataAbsU γd (1 : Qp).half d -∗
      dataTokB L g -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜C <+: C' ∧ (dataCrashCU d d' ∨
          ∃ D D', d.db = some D ∧ ¬ bkPreImageU D ∧
            d' = { d with db := some D', pend := none, ren := none, prov := none } ∧
            Skel.Model.Img skelP C' (dataOf D'))⌝ ∗ RestDBw c img eqD w' L' d' ∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; floorReg c.γr c.γsd γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hwlw Hpf0 #Hc0 #HDS Hda Htok Hcd #Hcr
  iunfold dataStoreB at HDS
  icases HDS with ⟨#Hinv, %hpure, #Hh, #Hfi⟩
  obtain ⟨hgn, hfs, hdf⟩ := hpure
  iunfold dataTokB at Htok
  iinv Hinv with Hb Hclose
  icases Hb with (>Hrep | ⟨-, >Htok'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htok Htok'
  imod Hclose $$ [Htok] with -
  · inext; iright; iframe Hcr Htok
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d0, Hw, -, #Hlp, Hpv, Hrow, %n, Hbit, Hpf, %ph, -, Htr, Hb⟩
  -- (I-S; WAL lead 60) the registry back from the store's invariant
  imod floorInvB_takeEq L c.γr c.γsd γd γf d0 d $$ [Hfi Hcr Hw Hda] with ⟨Hfreg, %e⟩
  · iframe Hfi Hcr Hw Hda
  subst e
  ihave #Hlp0 := optLb_orFalse WLb d.prov $$ Hlp
  ihave %hr := optLb_noRecord WLb hcG hw' d.prov $$ Hwlw Hlp0
  icases Hcd with ⟨⟨%R, Hin⟩, Hic⟩
  ihave #Himg := hImg
  ihave #Hdet := hDet
  ihave #Hgd : □ (⌜¬ noRecord w'⌝ → bootClosed g.γb) $$ []
  · iintro !> %h; iexfalso; ipureintro; exact h hw'
  ihave #HA2 : □ (∀ j, ⌜j ∈ ([] : List Nat)⌝ →
      (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)) $$ []
  · iintro !> %j %hj; cases hj
  cases ph with
  | rest v p k sp hd =>
    ihave #HL := rmLawW_of_live_noRecord γf WLb hcG hw' d $$ Hwlw
    imod bornRest_crashU Q L L' V' c img eqD γf g WLb n v p k sp hd w' d R hfs hdf hw' hr $$ Himg HL Hh Hb Hin Hic
      with ⟨%d', ⟨%hcu, -⟩, HR, -⟩
    imodintro
    iexists d', C
    iframe Hc0 HR Hfreg
    ipureintro; exact ⟨List.prefix_refl C, .inl hcu⟩
  | ropen js0 γo0 γc0 odb =>
    icases dataBodyB_ropen_stage1 c eqD L γf g WLb n d js0 γo0 γc0 odb $$ Hb with ⟨Hb, %hnot1⟩
    ihave #HpwT := floorPw_true (GF := GF) γf WLb
    imod bornROpen_crash Q L L' V' c img eqD γf g WLb w w' hcG d R C [] []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) (.inr hw') (pw := True)
      $$ Himg Hwlw Hc0 Hcr Hgd Hh Hb Hrow HA2 Hin Hic HpwT
      with (⟨%Dl, %Dn, %D', %C', #HC', %hok, #Hpre, -, HR⟩ | ⟨-, HR, -⟩)
    rotate_left
    · imodintro
      iexists { d with db := none, pend := none, ren := none, prov := none }, C
      iframe Hc0 HR Hfreg
      ipureintro
      exact ⟨List.prefix_refl C, .inl ⟨rfl, rfl, rfl, fun D hD => by simp [DA.dbOut] at hD⟩⟩
    ihave HR := restDBRP_w c img eqD w' L' _ $$ HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; by_cases h : D' = Dl <;> simp [daRest, h] at hj; exact hr j hj
    ihave HR := restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') hr'
      $$ HR
    icases Hpre with (%hpre | #Hl1)
    · imodintro
      iexists { daRest d Dl D' with prov := none }, C
      iframe Hc0
      isplitr; · ipureintro; exact ⟨List.prefix_refl C, .inl (dataCrashCU_rest d hok.2.2.2.1 hpre)⟩
      iframe Hfreg
      iunfold RestDBw
      rw [rmLawW_unprov]
      iexact HR
    · ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
      · iexact Hbit
      ihave %hv := monoNatLbOwn_valid g.γb _ n 1 $$ Hbit Hl1
      have hn1 : n = 1 := by omega
      obtain ⟨D0, hdb0, hnb0⟩ := hnot1 hn1
      have hID' : Skel.Model.Img skelP C' (dataOf D') := by
        rcases hok.2.2.2.1 with rfl | rfl
        · exact hok.2.2.2.2.1
        · exact hok.2.2.2.2.2
      imodintro
      iexists { daRest d Dl D' with prov := none }, C'
      iframe HC'
      isplitr
      · ipureintro
        refine ⟨hok.1, .inr ⟨D0, D', hdb0, hnb0, ?_, hID'⟩⟩
        cases d; simp [daRest]
      iframe Hfreg
      iunfold RestDBw
      rw [rmLawW_unprov]
      iexact HR
  | ren j =>
    isimp only [dataBodyB] at Hb
    icases Hb with ⟨%Dn, %Ds, %hds, -⟩
    exact absurd (hren.symm.trans hds.2.1) (by simp)
  | running x p u r logged =>
    icases dataBodyB_running_ne1 c eqD L γf g WLb n d x p u r logged $$ Hb with ⟨Hb, %hne1⟩
    isimp only [BornPh.inst] at Htr
    ihave #HpwT := floorPw_true (GF := GF) γf WLb
    imod bornRun_crash Q L L' V' c img eqD γf g WLb w w' hcG d R C [] []
        (fun j => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j)
        hfs hdf hQ (fun _ => .rfl) (gnAtB_rcAtF hgn) hgn (fun _ _ => True) (fun _ _ h => absurd trivial h) x p u r logged hren True
        (fun _ _ _ => trivial)
      $$ Himg Hdet Hwlw Hc0 Hcr Hgd Hh Hb Hrow Htr [] HA2 Hin Hic HpwT
      with ⟨%Dl, %Dn, %D', %C', -, %hok, #Hpre, -, HR⟩
    · iintro !> %γc %k %Dl %Dn %_ %_ - - Hrm
      ihave #HL := rmLawW_of_live_noRecord γf WLb hcG hw' d $$ Hwlw
      ihave Hk := HL $$ %k Hrm
      iapply (rmLawW_noRecord hw' d k) $$ Hk
    have ed : ({ d with snaps := snapsKeep (fun _ => True) d.snaps } : DA) = d := by
      cases d; simp only [snapsKeep_true]
    simp only [ed] at hok
    rw [ed]
    icases Hpre with (%hpre | #Hl1)
    rotate_left
    · iexfalso
      ihave %hlt := preFinB_lt g.γpf g.γb _ n $$ Hpf0 Hpf [Hbit]
      · iexact Hbit
      ihave %hv := monoNatLbOwn_valid g.γb _ n 1 $$ Hbit Hl1
      ipureintro; omega
    ihave HR := restDBRP_w c img eqD w' L' _ $$ HR
    iunfold RestDBw at HR
    have hr' : ∀ j, (daRest d Dl D').prov = some j → j = 0 := by
      intro j hj; by_cases h : D' = Dl <;> simp [daRest, h] at hj; exact hr j hj
    ihave HR := restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' (daRest d Dl D')) L' (daRest d Dl D') hr'
      $$ HR
    imodintro
    iexists { daRest d Dl D' with prov := none }, C
    iframe Hc0
    isplitr; · ipureintro; exact ⟨List.prefix_refl C, .inl (dataCrashCU_rest d hok.2.2.2 hpre)⟩
    iframe Hfreg
    iunfold RestDBw
    rw [rmLawW_unprov]
    iexact HR


/-! ### v6.1 item 3's tests at the store level (Data/K1 step 4, ledger fdcd861410f) -/

/-- **Test 2 (a crash at the boot rest, stage 0)**: the store opened beside a WAL with no record (the fresh path's
registration) returns the `Finalize` token; a crash right then, the WAL crashed to no record, gives arm `U`'s
successor (`dataStoreB_crashCoreU` at the `rest` arm). -/
example (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (V' : Hist) (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (eqD : backend.Data → backend.Data → Prop)
    (γd : GName) (d : DA) (Cl : List LogEntry) (WLb : GName → Nat → IProp GF) [∀ γf j, Timeless (WLb γf j)]
    (w w' : Robust.WalAbs) (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd)
    (hImgC : ∀ D, d.db = some D → Skel.Model.Img skelP Cl (dataOf D)) (hdbw : d.db = none → noRecord w)
    (hw : noRecord w) (hcG : Skel.Model.walAbsCrashG (walOf w) (walOf w')) (hw' : noRecord w')
    (hren : d.ren = none) (hQ : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hImg : ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ RestDBwF c img eqD w L d -∗ skelClb c.γ.cl Cl -∗ dataAbsU γd (1 : Qp).half d -∗ dataAbsU γd (1 : Qp).half d -∗
      (□ ∀ γf, walBootPin γf w -∗
        □ ∀ j, ⌜d.prov = some j ∨
          (Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w)))⌝ -∗ WLb γf j) -∗
      (□ ∀ γf j, WLb γf j -∗
        ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝) -∗
      iprop((∃ R, dataInU L L' Q R c.dd V') ∗
        idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L'))) -∗
      crashed (hC := (atCtxD L).goose_crashGS) ={⊤}=∗
      ∃ (d' : DA) (C' : List LogEntry), skelClb c.γ.cl C' ∗
        ⌜Cl <+: C' ∧ (dataCrashCU d d' ∨
          ∃ D D', d.db = some D ∧ ¬ bkPreImageU D ∧
            d' = { d with db := some D', pend := none, ren := none, prov := none } ∧
            Skel.Model.Img skelP C' (dataOf D'))⌝ ∗ RestDBw c img eqD w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hr #Hcl Hd1 Hd2 #Hwb #Hwl Hcd #Hcr
  imod dataOpenB c img eqD L ⊤ γd d Cl (fun _ => False) WLb w hfs hdf hImgC (fun j hj => by cases hj) (fun _ j hj => by cases hj) hdbw (fun h => absurd hw h) $$ Hr Hcl Hd1 Hwb
    with ⟨%γf, %g, -, -, -, #HDS, Htok, -, (%hn | Hpf)⟩
  · exact absurd hw hn
  ihave #Hwlf : □ ∀ j, WLb γf j -∗
      ⌜Skel.Model.walDurCommitGe (walOf w) j ∧ (0 < j → Skel.Model.walSyncedPos (walOf w))⌝ $$ []
  · iintro !> %j Hj; iapply Hwl $$ %γf %j Hj
  imod dataStoreB_crashCoreU Q L L' V' c img eqD g γd γf (WLb γf) hQ hImg hDet d Cl w w' hcG hw' hren
    $$ Hwlf Hpf Hcl HDS Hd2 Htok Hcd Hcr with ⟨%d', %C', #HC', %hok, HR, -⟩
  imodintro
  iexists d', C'
  iframe HC' HR
  ipureintro; exact hok

/-- **Test 4 (the removal window)**: a crash with `removeBackendDurably`'s unlink durable leaves `d.removed`, an arm-`U`
successor (no backend; `bornRest_crashU`'s second outcome). -/
example (d : DA) : dataCrashCU d d.removed :=
  ⟨rfl, rfl, rfl, fun D hD => by simp [DA.dbOut, DA.removed] at hD⟩

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
