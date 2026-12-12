/- Lean-first (no Rocq counterpart).

**K1's pure laws through the maps over the real image, at `skelKR`** (B8 step 3; K3 rows A1-A8 ported from
`skel/MapsLaws.lean`'s `skelK` to `skelPB`; `notes/crash-dev/kveq.md`, "B8"). `skelKR cl confOf` is `skelK cl` with
the parameters `skelPB Conf confAt` (the key-value state read off the buckets, `skel/MapsR.lean`), `αd := dataAOfR
confOf` and `αw := walOfR` (milestone 1's `walOf` at `skelPB`'s read-back states: the entries are the same `LogEntry`).
Each law is the skeleton's exact hypothesis (`FreshSpecs.ifFirst`, `IF_crashU.law`, `IF_crashR.law`,
`IF_createMOk.law`, `IF_removed.law`, `IF_discard.law`, `IF_open.law`, `IF_preImage.law`), proved as milestone 1's
from K1's lemmas (`bootStage_img`, `IF_empty`, `IF_congr`, `dbOK_zero`) and the maps' laws (`dataAOfR_*`,
`preCreate_dataOfR*`, `durOut_dataAOfR`). The developer invariant is I-F (with I-B of the received images, I-S's
index-0 record), at `bootstrap.go:52-158`.

Defs tier: definitions and pure lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalAbs WalMeta walAbsCrash)
open Perennial.EtcdGrove.Skel.Model (IF Img bootStage preCreate durOut MOk bootStage_img preCreate_bootStage)

section pure
variable [GooseExts]
variable {Conf : Type} {confAt : List LogEntry → Conf}

/-- **What a restart reads back, over `skelPB`** (B7 at B8's parameters; I-R/I-W; `bootstrap.go:513-554`,
`wal.go:414-561`): milestone 1's `rsOf`, field for field (`skelPB`'s entries are `LogEntry`, as `skelP`'s). -/
def rsOfR (σ : StorContents) : Skel.Model.RS (skelPB Conf confAt) where
  snapIdx := σ.b
  snapTerm := uint.nat σ.base.term'
  snapConf := σ.snap.map (fun s => confOf s.Metadata'.ConfState')
  recs := [σ.b]
  term := uint.nat σ.hs.Term'
  vote := uint.nat σ.hs.Vote'
  commit := σ.rcommit
  ent := fun k => if σ.b < k then (σ.ents[k - σ.b - 1]?).map LogEntry.ofEntryM else .none

/-- **`αw` over `skelPB`** (B7; I-W; `wal.go:102-283`): milestone 1's `walOf` through `rsOfR`. -/
def walOfR : WalAbs → Skel.Model.WalAbsG (skelPB Conf confAt).Md (Skel.Model.RS (skelPB Conf confAt))
  | .none => .none
  | .made md H m => .made md (H.map rsOfR) m

/-- **`αw` commutes with the crash** (B7; I-W: `wal.go:1521-1533`, a synced prefix survives). -/
theorem walOfR_crash {w w' : WalAbs} (h : walAbsCrash w w') :
    Skel.Model.walAbsCrashG (walOfR (Conf := Conf) (confAt := confAt) w) (walOfR w') := by
  cases w with
  | none => cases h; rfl
  | made md H m =>
    obtain ⟨j, hm, hj, rfl⟩ := h
    exact ⟨j, hm, by simpa using hj, by simp [walOfR, List.map_take]⟩

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable {Conf : Type} {confAt : List LogEntry → Conf}

set_option warn.classDefReducibility false in
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The skeleton's view of K1 over the real image, for the cluster `cl`** (B1 at `skelPB`, B7, B8, B9): the
ConfState read by `confOf` (a parameter, as `skelPB`'s `confAt`). -/
def skelKR (cl : Cluster) (confOf : backend.Data → Conf) : SkelK GF where
  P := skelPB Conf confAt
  αw := walOfR
  αd := dataAOfR confOf
  Clb := skelClb cl
  Clb_persistent := fun C => skelClb_persistent cl C
  Clb_timeless := fun C => skelClb_timeless cl C

variable (cl : Cluster) (confOf : backend.Data → Conf)

/-- **B9 at `skelKR`**: the empty committed log is a lower bound (`isCommittedLogLb_nil`; milestone 1's `skelClb`,
unchanged: `skelPB`'s entries are `LogEntry`). -/
theorem skelKR_Clb_nil : ⊢ (skelKR (GF := GF) (confAt := confAt) cl confOf).Clb [] := by
  show ⊢ skelClb cl []
  unfold skelClb; exact isCommittedLogLb_nil cl

/-- **B10 at `skelKR`: two lower bounds are comparable** (`Clb_cmp.law`; raft's `isCommittedLogLb_agree`). -/
theorem skelKR_Clb_cmp :
    Clb_cmp.law (skelKR (GF := GF) (confAt := confAt) cl confOf).P (skelKR (GF := GF) (confAt := confAt) cl confOf).Clb :=
  skelK_Clb_cmp (GF := GF) cl

/-- Arm `U`'s pure part at `skelKR`, unfolded (I-F). -/
theorem skelKR_armU_iff (C : List LogEntry) (w : WalAbs) (d : DA) :
    (skelKR (GF := GF) (confAt := confAt) cl confOf).armU C w d ↔
      ((walOfR (Conf := Conf) (confAt := confAt) w = .none ∨ ∃ md H m, walOfR (Conf := Conf) (confAt := confAt) w = .made md H m ∧
        m ≤ H.length ∧ Skel.Model.allBlank (skelPB Conf confAt) H) ∧
        IF (skelPB Conf confAt) C (walOfR w) (dataAOfR confOf d) ∧
        (∀ j D, (dataAOfR (confAt := confAt) confOf d).snaps j = .some D → Img (skelPB Conf confAt) C D ∧ j ≤ D.ci) ∧
        (dataAOfR (confAt := confAt) confOf d).ren = .none ∧
        Skel.Model.WDOk (walOfR (Conf := Conf) (confAt := confAt) w) (dataAOfR (confAt := confAt) confOf d)) := Iff.rfl

/-- `dataCrashP` at `skelKR`, unfolded (I-F, I-B). -/
theorem skelKR_dataCrashP_iff (d d' : DA) :
    dataCrashP (skelKR (GF := GF) (confAt := confAt) cl confOf) d d' ↔
      ((dataAOfR (confAt := confAt) confOf d').snaps = (dataAOfR confOf d).snaps ∧
        (dataAOfR (confAt := confAt) confOf d').ren = .none ∧ (dataAOfR (confAt := confAt) confOf d').prov = .none ∧
        ∀ D, durOut (skelPB Conf confAt) (dataAOfR confOf d') D →
          bootStage (skelPB Conf confAt) D ∨ durOut (skelPB Conf confAt) (dataAOfR confOf d) D) := Iff.rfl

/-- `dataCrashPU` at `skelKR`, unfolded (I-F, D3-13). -/
theorem skelKR_dataCrashPU_iff (d d' : DA) :
    dataCrashPU (skelKR (GF := GF) (confAt := confAt) cl confOf) d d' ↔
      ((dataAOfR (confAt := confAt) confOf d').snaps = (dataAOfR confOf d).snaps ∧
        (dataAOfR (confAt := confAt) confOf d').ren = .none ∧ (dataAOfR (confAt := confAt) confOf d').prov = .none ∧
        ∀ D, durOut (skelPB Conf confAt) (dataAOfR confOf d') D →
          preCreate (skelPB Conf confAt) D ∨ durOut (skelPB Conf confAt) (dataAOfR confOf d) D) := Iff.rfl

/-- **`dataCrashPU` from the real directories** (row D6 before `Finalize`; I-F, D3-13; `tx.go:615-624`,
`bootstrap.go:322-345`): the received images kept, no rename, and every backend the crash leaves at stored index 0
and a pre-`Create` image (`bkPreImageU`: it then holds the start state, `kvOfData_pre`), or held before. -/
theorem skelKR_dataCrashPU_of {d d' : DA} (hs : d'.snaps = d.snaps) (hr : d'.ren = .none) (hp : d'.prov = .none)
    (hb : ∀ D0, (d'.db = .some D0 ∨ d'.pend = .some D0) →
      (uint.nat (metaIdx D0) = 0 ∧ bkPreImageU D0) ∨ d.db = .some D0 ∨ d.pend = .some D0) :
    dataCrashPU (skelKR (GF := GF) (confAt := confAt) cl confOf) d d' := by
  apply (skelKR_dataCrashPU_iff cl confOf d d').2
  refine ⟨by funext j; simp [hs], hr, by simp [hp], fun D hD => ?_⟩
  obtain ⟨D0, hD0, rfl⟩ := (durOut_dataAOfR confOf).1 hD
  rcases hb D0 hD0 with h | h
  · exact .inl (preCreate_dataOfR_of confOf h.2 h.1)
  · exact .inr ((durOut_dataAOfR confOf).2 ⟨D0, h, rfl⟩)

/-- **`dataCrashP` from the real directories** (row D6 after `Finalize`; I-B, `tx.go:615-624`): the received images
kept, no rename, and every backend the crash leaves a boot stage in K1's terms (stored index 0 and the start state up
to ≈: unlike milestone 1's `skelK_dataCrashP_of`, the index alone does not say it), or held before. -/
theorem skelKR_dataCrashP_of {d d' : DA} (hs : d'.snaps = d.snaps) (hr : d'.ren = .none) (hp : d'.prov = .none)
    (hb : ∀ D0, (d'.db = .some D0 ∨ d'.pend = .some D0) →
      bootStage (skelPB Conf confAt) (dataOfR confOf D0) ∨ d.db = .some D0 ∨ d.pend = .some D0) :
    dataCrashP (skelKR (GF := GF) (confAt := confAt) cl confOf) d d' := by
  apply (skelKR_dataCrashP_iff cl confOf d d').2
  refine ⟨by funext j; simp [hs], hr, by simp [hp], fun D hD => ?_⟩
  obtain ⟨D0, hD0, rfl⟩ := (durOut_dataAOfR confOf).1 hD
  rcases hb D0 hD0 with h | h
  · exact .inl h
  · exact .inr ((durOut_dataAOfR confOf).2 ⟨D0, h, rfl⟩)

/-- **A1, `FreshSpecs.ifFirst`** at `skelKR` (I-F; `bootstrap.go:52-76`, a first start's empty directories). -/
theorem skelKR_ifFirst : (skelKR (GF := GF) (confAt := confAt) cl confOf).armU [] .none DA.fresh := by
  apply (skelKR_armU_iff cl confOf [] .none DA.fresh).2
  refine ⟨.inl rfl, ?_, ?_, rfl, Skel.Model.WDOk_of_none rfl rfl⟩
  · rw [dataAOfR_fresh]; exact Skel.Model.IF_empty [] _
  · intro j D h; rw [dataAOfR_fresh] at h; cases h

/-- I-F at an unborn `walOfR w` from a pre-`Create` backend or a backend I-F already covers (I-F, D3-13). -/
theorem IF_unborn_ofR {C : List LogEntry} {w : WalAbs} {d d' : DA}
    (hw : walOfR (Conf := Conf) (confAt := confAt) w = .none ∨
      ∃ md H m, walOfR (Conf := Conf) (confAt := confAt) w = .made md H m ∧ m ≤ H.length ∧
        Skel.Model.allBlank (skelPB Conf confAt) H)
    (hF : IF (skelPB Conf confAt) C (walOfR w) (dataAOfR confOf d))
    (hb : ∀ D, durOut (skelPB Conf confAt) (dataAOfR confOf d') D →
      preCreate (skelPB Conf confAt) D ∨ durOut (skelPB Conf confAt) (dataAOfR confOf d) D) :
    IF (skelPB Conf confAt) C (walOfR w) (dataAOfR confOf d') := by
  rcases hw with h | ⟨md, H, m, h, -, -⟩
  · rw [h] at hF ⊢
    intro D hD
    rcases hb D hD with hb | ho
    · exact hb
    · exact hF D ho
  · rw [h] at hF ⊢
    intro hbl D hD
    rcases hb D hD with hb | ho
    · exact bootStage_img C (preCreate_bootStage hb)
    · exact hF hbl D ho

/-- **A2, `IF_crashU.law`** at `skelKR` (I-F, I-B; `wal.go:1368`, `tx.go:615-624`). -/
theorem skelKR_IF_crashU : IF_crashU.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro Cl w w' d d' hU hc hd
  replace hU := (skelKR_armU_iff cl confOf Cl w d).1 hU
  apply (skelKR_armU_iff cl confOf Cl w' d').2
  replace hd := (skelKR_dataCrashPU_iff cl confOf d d').1 hd
  obtain ⟨hw, hF, hS, hR, -⟩ := hU
  obtain ⟨hsn, hren, hprov, hheld⟩ := hd
  have hwc := walOfR_crash (Conf := Conf) (confAt := confAt) hc
  rcases hw with h | ⟨md, H, m, h, -, hb⟩
  · rw [h] at hwc
    have h' : walOfR (Conf := Conf) (confAt := confAt) w' = .none := hwc
    refine ⟨.inl h', ?_, by rw [hsn]; exact hS, hren, Skel.Model.WDOk_of_none hren hprov⟩
    rw [h']; rw [h] at hF
    intro D hD
    rcases hheld D hD with hp | ho
    · exact hp
    · exact hF D ho
  · rw [h] at hwc
    obtain ⟨j, -, hj, he⟩ := hwc
    refine ⟨.inr ⟨md, H.take j, j, he, by simp only [List.length_take]; omega, Skel.Model.allBlank_take hb j⟩, ?_,
      by rw [hsn]; exact hS, hren, Skel.Model.WDOk_of_none hren hprov⟩
    rw [he]; rw [h] at hF
    intro _ D hD
    rcases hheld D hD with hp | ho
    · exact bootStage_img Cl (preCreate_bootStage hp)
    · exact hF hb D ho

/-- **A3, `IF_crashR.law`** at `skelKR` (I-F, I-B; `wal.go:131-287`). -/
theorem skelKR_IF_crashR : IF_crashR.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro Cl A d d' md hM hd
  apply (skelKR_armU_iff cl confOf Cl (.made md [] 0) d').2
  replace hd := (skelKR_dataCrashP_iff cl confOf d d').1 hd
  obtain ⟨hsn, hren, hprov, hheld⟩ := hd
  have hM' : MOk (P := skelPB Conf confAt) Cl (dataAOfR confOf d) A := hM
  have hw : walOfR (Conf := Conf) (confAt := confAt) (.made md [] 0) = .made md [] 0 := rfl
  refine ⟨.inr ⟨md, [], 0, hw, Nat.le_refl _, Skel.Model.allBlank_nil⟩, ?_, ?_, hren,
    Skel.Model.WDOk_of_none hren hprov⟩
  · rw [hw]
    intro _ D hD
    rcases hheld D hD with hb | ho
    · exact bootStage_img Cl hb
    · exact hM'.1.1 D ho
  · rw [hsn]; intro j D h; exact ⟨hM'.1.2 j D h, hM'.2.1 j D h⟩

/-- **A4, `IF_createMOk.law`** at `skelKR` (I-F, I-S; `wal.go:209`, the index-0 snapshot record). -/
theorem skelKR_IF_createMOk : IF_createMOk.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro C w d hU hdb
  replace hU := (skelKR_armU_iff cl confOf C w d).1 hU
  obtain ⟨hw, hF, hS, hR, -⟩ := hU
  show MOk (P := skelPB Conf confAt) C (dataAOfR confOf d) [0]
  refine ⟨⟨?_, fun j D h => (hS j D h).1⟩, fun j D h => (hS j D h).2, ?_, ?_, ?_⟩
  · rcases hw with h | ⟨md, H, m, h, -, hb⟩
    · rw [h] at hF; intro D hD; exact bootStage_img C (preCreate_bootStage (hF D hD))
    · rw [h] at hF; exact hF hb
  · intro h; apply hdb; simpa using h
  · intro j hj; simp at hj; subst hj; exact Skel.Model.dbOK_zero _
  · intro k hk; rw [hR] at hk; cases hk

/-- **A5, `IF_removed.law`** at `skelKR` (I-F; `bootstrap.go:302-320`). -/
theorem skelKR_IF_removed : IF_removed.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro C w d hU
  replace hU := (skelKR_armU_iff cl confOf C w d).1 hU
  apply (skelKR_armU_iff cl confOf C w (DA.removed d)).2
  obtain ⟨hw, hF, hS, -, -⟩ := hU
  refine ⟨hw, Skel.Model.IF_congr (fun D hD => ?_) hF, hS, rfl, Skel.Model.WDOk_of_none rfl rfl⟩
  exfalso
  rcases hD with h | h <;> simp [DA.removed] at h

/-- **A6, `IF_discard.law`** at `skelKR` (I-F at `w = none`; `bootstrap.go:89-96`, `unsaved.go:105-120`). -/
theorem skelKR_IF_discard : IF_discard.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro C w d hU hdb hpend
  replace hU := (skelKR_armU_iff cl confOf C w d).1 hU
  apply (skelKR_armU_iff cl confOf C .none d).2
  obtain ⟨hw, hF, hS, hR, hWD⟩ := hU
  refine ⟨.inl rfl, ?_, hS, hR, Skel.Model.WDOk_unsynced hWD (Skel.Model.not_walSyncedPos_unborn hw) hR⟩
  show ∀ D, durOut (skelPB Conf confAt) (dataAOfR confOf d) D → preCreate (skelPB Conf confAt) D
  intro D hD
  exfalso
  rcases hD with h | h
  · simp [hdb] at h
  · simp [hpend] at h

/-- **A7, `IF_open.law`** at `skelKR` (I-F, I-B; `bootstrap.go:322-345`): the empty backend is pre-`Create`
(`preCreate_dataOfR_empty`: index 0, the start state). -/
theorem skelKR_IF_open : IF_open.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro C w d hU
  replace hU := (skelKR_armU_iff cl confOf C w d).1 hU
  apply (skelKR_armU_iff cl confOf C w (openStep d)).2
  obtain ⟨hw, hF, hS, hR, hWD⟩ := hU
  cases hdb : d.db with
  | some D0 =>
    have he : openStep d = d := by unfold openStep; rw [hdb]
    rw [he]; exact ⟨hw, hF, hS, hR, hWD⟩
  | none =>
    have he : openStep d = { d with db := .some ∅ } := by unfold openStep; rw [hdb]
    rw [he]
    refine ⟨hw, IF_unborn_ofR confOf hw hF (fun D hD => ?_), hS, hR, Skel.Model.WDOk_congr hWD rfl rfl⟩
    rcases hD with h | h
    · left
      have : D = dataOfR confOf ∅ := by simpa using h.symm
      subst this; exact preCreate_dataOfR_empty confOf
    · right; exact .inr h

/-- **A8, `IF_preImage.law`** at `skelKR` (I-F, D3-13; `bootstrap.go:118` before `:126`): through `dataOfR`,
pre-`Create` is `bkPreImageU` (`preCreate_dataOfR`). -/
theorem skelKR_IF_preImage : IF_preImage.law (skelKR (GF := GF) (confAt := confAt) cl confOf) := by
  intro C d hU D0 hdb
  replace hU := (skelKR_armU_iff cl confOf C .none d).1 hU
  obtain ⟨-, hF, -, -, -⟩ := hU
  exact preCreate_dataOfR confOf (hF (dataOfR confOf D0) ((durOut_dataAOfR confOf).2 ⟨D0, hdb, rfl⟩))

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
