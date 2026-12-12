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
  icases H with ⟨%hpr, ⟨%R, %jd, %hd, %om, %os, %M, %E, %hf, #Hconv, Hl0, Hl1, Hos, Hroot⟩, #Hid⟩
  iunfold RestDBwP
  isplitr; · ipureintro; exact hpr
  isplitl [Hl0 Hl1 Hos Hroot]
  · iexists R, jd, hd, om, os, M, E
    isplitr; · ipureintro; exact hf
    iframe Hconv Hl0 Hl1 Hroot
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
    (γf : GName) (g : DataGB) (WLb : Nat → IProp GF) (n : Nat) (v : Option (Ino × NamesH × NamesH))
    (w' : Robust.WalAbs) (d : DA) (R : Roots)
    (hfs : ∃ cx, theFs GF = some cx) (hdf : DirFits c.dd) (hw' : noRecord w')
    (hr : ∀ j, d.prov = some j → j = 0) :
    ⊢ □ (∀ i D, img L i D -∗ img L' i D) -∗ □ (∀ k, rmLiveB γf WLb k -∗ rmLawW w' d k) -∗
      dataHandB c img L γf WLb g -∗
      dataBodyB c eqD L γf g WLb n d (.rest v) -∗ dataInU L L' Q R c.dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')) ={⊤}=∗
      ∃ d' : DA, ⌜dataCrashCU d d' ∧ (d' = { d with prov := none } ∨ (v ≠ none ∧ d' = d.removed))⌝ ∗
        RestDBw c img eqD w' L' d' := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Himg #HL #Hh Hb Hin Hic
  ihave H := bornRest_join c img eqD L γf g WLb n v d $$ [Hb]
  · iframe Hh Hb
  iunfold bornRestF at H
  icases H with ⟨HR, -⟩
  icases restDBwP_pr c img eqD (n < 2) (bornWin v n) (rmLiveB γf WLb) L d $$ HR with ⟨HR, %hpr⟩
  ihave #HL2 : □ (∀ k, rmLiveB γf WLb k -∗ rmLawW (GF := GF) w' { d with prov := none } k) $$ []
  · iintro !> %k H
    ihave H := HL $$ %k H
    iapply rmLawW_mono w' d { d with prov := none } (fun _ h => h) k $$ H
  ihave #HL' : □ (∀ k, rmLawW (GF := GF) w' { d with prov := none } k -∗ rmLawW w' d.removed k) $$ []
  · iintro !> %k H
    iapply rmLawW_mono w' { d with prov := none } d.removed (fun _ _ D hD => by simp [DA.removed] at hD) k $$ H
  imod restDBwP_crash Q L L' V' c img eqD (o := n < 2) (o' := noRecord w') (fun _ => hw') (bornWin v n) noWin
      (v ≠ none ∧ n = 0) (fun _ _ h hu => bornWin_open h hu) (fun _ => rfl) (rmLiveB γf WLb)
      (rmLawW w' { d with prov := none }) (rmLawW w' d.removed) d R hfs hdf $$ Himg HL2 HL' HR Hin Hic
      with (HR | ⟨%hW, HR⟩)
  · imodintro
    iexists { d with prov := none }
    isplitr
    · ipureintro; exact ⟨⟨rfl, hpr.2, rfl, fun D hD => .inr hD⟩, .inl rfl⟩
    iunfold RestDBw
    iapply restDBwP_unprov c img eqD (noRecord w') noWin (rmLawW w' { d with prov := none }) L' d hr $$ HR
  · imodintro
    iexists d.removed
    isplitr
    · ipureintro
      refine ⟨⟨rfl, rfl, rfl, fun D hD => ?_⟩, .inr ⟨hW.1.1, rfl⟩⟩
      simp [DA.dbOut, DA.removed] at hD
    iunfold RestDBw
    iexact HR

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
