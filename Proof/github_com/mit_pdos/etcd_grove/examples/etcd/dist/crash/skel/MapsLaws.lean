/- Lean-first (no Rocq counterpart).

**K1's pure laws through the maps, at `skelK`** (milestone 1, K3 rows A1-A7; etcd-grove-d4 hSC, 2026-12-11;
`notes/crash-dev/obligations.md`). Each is the skeleton's exact hypothesis (`FreshSpecs.ifFirst`, `IF_crashU.law`,
`IF_crashR.law`, `IF_createMOk.law`, `IF_removed.law`, `IF_discard.law`, `IF_open.law`) at the realization of
`skel/Maps.lean`, proved from K1's lemmas (`bootStage_img`, `IF_empty`, `IF_congr`, `dbOK_zero`) and the maps' laws. The
developer invariant is I-F (with I-B of the received images, I-S's index-0 record), at `bootstrap.go:52-158`.

Defs tier: pure lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh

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

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- The empty data directory is K1's empty one (B8, the `fresh` law; I-B, `bootstrap.go:302-345` on an empty
directory). -/
theorem dataAOf_fresh : dataAOf DA.fresh = Skel.Model.DataAbs.empty skelP := rfl

/-- Arm `U`'s pure part at `skelK`, unfolded (I-F). -/
theorem skelK_armU_iff (cl : Cluster) (C : List LogEntry) (w : WalAbs) (d : DA) :
    (skelK (GF := GF) cl).armU C w d ↔
      ((walOf w = .none ∨ ∃ md H m, walOf w = .made md H m ∧ m ≤ H.length ∧ Skel.Model.allBlank skelP H) ∧
        IF skelP C (walOf w) (dataAOf d) ∧
        (∀ j D, (dataAOf d).snaps j = .some D → Img skelP C D ∧ j ≤ D.ci) ∧ (dataAOf d).ren = .none ∧
        Skel.Model.WDOk (walOf w) (dataAOf d)) := Iff.rfl

/-- `dataCrashP` at `skelK`, unfolded (I-F, I-B). -/
theorem skelK_dataCrashP_iff (cl : Cluster) (d d' : DA) :
    dataCrashP (skelK (GF := GF) cl) d d' ↔
      ((dataAOf d').snaps = (dataAOf d).snaps ∧ (dataAOf d').ren = .none ∧ (dataAOf d').prov = .none ∧
        ∀ D, durOut skelP (dataAOf d') D → bootStage skelP D ∨ durOut skelP (dataAOf d) D) := Iff.rfl

/-- **`dataCrashP` from the real directories** (for the data store's crash, row D6; I-B, `tx.go:615-624`): the received
images kept, no rename, and every backend the crash leaves at stored index 0 or held before. -/
theorem skelK_dataCrashP_of (cl : Cluster) {d d' : DA} (hs : d'.snaps = d.snaps) (hr : d'.ren = .none) (hp : d'.prov = .none)
    (hb : ∀ D0, (d'.db = .some D0 ∨ d'.pend = .some D0) →
      uint.nat (metaIdx D0) = 0 ∨ d.db = .some D0 ∨ d.pend = .some D0) :
    dataCrashP (skelK (GF := GF) cl) d d' := by
  apply (skelK_dataCrashP_iff cl d d').2
  refine ⟨by funext j; simp [hs], hr, by simp [hp], fun D hD => ?_⟩
  obtain ⟨D0, hD0, rfl⟩ := durOut_dataAOf.1 hD
  rcases hb D0 hD0 with h | h
  · exact .inl (bootStage_dataOf.2 h)
  · exact .inr (durOut_dataAOf.2 ⟨D0, h, rfl⟩)

/-- `dataCrashPU` at `skelK`, unfolded (I-F, D3-13). -/
theorem skelK_dataCrashPU_iff (cl : Cluster) (d d' : DA) :
    dataCrashPU (skelK (GF := GF) cl) d d' ↔
      ((dataAOf d').snaps = (dataAOf d).snaps ∧ (dataAOf d').ren = .none ∧ (dataAOf d').prov = .none ∧
        ∀ D, durOut skelP (dataAOf d') D → preCreate skelP D ∨ durOut skelP (dataAOf d) D) := Iff.rfl

/-- **`dataCrashPU` from the real directories** (for the data store's crash before `Finalize`, row D6 split by the
stage; I-F, D3-13; `tx.go:615-624`, `bootstrap.go:322-345`): the received images kept, no rename, and every backend
the crash leaves at stored index 0 and a pre-`Create` image (`bkPreImageU`), or held before. -/
theorem skelK_dataCrashPU_of (cl : Cluster) {d d' : DA} (hs : d'.snaps = d.snaps) (hr : d'.ren = .none) (hp : d'.prov = .none)
    (hb : ∀ D0, (d'.db = .some D0 ∨ d'.pend = .some D0) →
      (uint.nat (metaIdx D0) = 0 ∧ bkPreImageU D0) ∨ d.db = .some D0 ∨ d.pend = .some D0) :
    dataCrashPU (skelK (GF := GF) cl) d d' := by
  apply (skelK_dataCrashPU_iff cl d d').2
  refine ⟨by funext j; simp [hs], hr, by simp [hp], fun D hD => ?_⟩
  obtain ⟨D0, hD0, rfl⟩ := durOut_dataAOf.1 hD
  rcases hb D0 hD0 with h | h
  · exact .inl h
  · exact .inr (durOut_dataAOf.2 ⟨D0, h, rfl⟩)

/-- **A1, `FreshSpecs.ifFirst`** (I-F; `bootstrap.go:52-76`, a first start's empty directories): arm `U`'s pure part
at the empty committed log, no WAL and the empty data directory. -/
theorem skelK_ifFirst (cl : Cluster) : (skelK (GF := GF) cl).armU [] .none DA.fresh := by
  apply (skelK_armU_iff cl [] .none DA.fresh).2
  refine ⟨.inl rfl, ?_, ?_, rfl, Skel.Model.WDOk_of_none rfl rfl⟩
  · rw [dataAOf_fresh]; exact Skel.Model.IF_empty [] _
  · intro j D h; rw [dataAOf_fresh] at h; cases h

/-- I-F at an unborn `walOf w` from a pre-`Create` backend or a backend I-F already covers (I-F, D3-13). -/
theorem IF_unborn_of {C : List LogEntry} {w : WalAbs} {d d' : DA}
    (hw : walOf w = .none ∨ ∃ md H m, walOf w = .made md H m ∧ m ≤ H.length ∧ Skel.Model.allBlank skelP H)
    (hF : IF skelP C (walOf w) (dataAOf d))
    (hb : ∀ D, durOut skelP (dataAOf d') D → preCreate skelP D ∨ durOut skelP (dataAOf d) D) :
    IF skelP C (walOf w) (dataAOf d') := by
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

/-- **A2, `IF_crashU.law`** (I-F, I-B; `wal.go:1368`, `tx.go:615-624`): arm `U`'s pure part survives an unborn WAL's
crash (which is the identity on an unborn WAL: `walOf_crash`, `walAbsCrashG`) beside the data's crash before `Finalize`
(`dataCrashPU`: a pre-`Create` backend; I-F, D3-13). -/
theorem skelK_IF_crashU (cl : Cluster) : IF_crashU.law (skelK (GF := GF) cl) := by
  intro Cl w w' d d' hU hc hd
  replace hU := (skelK_armU_iff cl Cl w d).1 hU
  apply (skelK_armU_iff cl Cl w' d').2
  replace hd := (skelK_dataCrashPU_iff cl d d').1 hd
  obtain ⟨hw, hF, hS, hR, -⟩ := hU
  obtain ⟨hsn, hren, hprov, hheld⟩ := hd
  have hwc := walOf_crash hc
  rcases hw with h | ⟨md, H, m, h, -, hb⟩
  · rw [h] at hwc
    have h' : walOf w' = .none := hwc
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

/-- **A3, `IF_crashR.law`** (I-F, I-B; `wal.go:131-287`: a created WAL with no `Save` crashes to itself): K1's slice
predicate and a boot-stage data crash give arm `U`'s pure part at `made md [] 0`. -/
theorem skelK_IF_crashR (cl : Cluster) : IF_crashR.law (skelK (GF := GF) cl) := by
  intro Cl A d d' md hM hd
  apply (skelK_armU_iff cl Cl (.made md [] 0) d').2
  replace hd := (skelK_dataCrashP_iff cl d d').1 hd
  obtain ⟨hsn, hren, hprov, hheld⟩ := hd
  have hM' : MOk (P := skelP) Cl (dataAOf d) A := hM
  have hw : walOf (.made md [] 0) = .made md [] 0 := rfl
  refine ⟨.inr ⟨md, [], 0, hw, Nat.le_refl _, Skel.Model.allBlank_nil⟩, ?_, ?_, hren,
    Skel.Model.WDOk_of_none hren hprov⟩
  · rw [hw]
    intro _ D hD
    rcases hheld D hD with hb | ho
    · exact bootStage_img Cl hb
    · exact hM'.1.1 D ho
  · rw [hsn]; intro j D h; exact ⟨hM'.1.2 j D h, hM'.2.1 j D h⟩

/-- **A4, `IF_createMOk.law`** (I-F, I-S; `wal.go:209`, the index-0 snapshot record): at an unborn WAL with a backend,
arm `U` gives K1's `MOk` with the index-0 receipt (`dbOK_zero`). -/
theorem skelK_IF_createMOk (cl : Cluster) : IF_createMOk.law (skelK (GF := GF) cl) := by
  intro C w d hU hdb
  replace hU := (skelK_armU_iff cl C w d).1 hU
  obtain ⟨hw, hF, hS, hR, -⟩ := hU
  show MOk (P := skelP) C (dataAOf d) [0]
  refine ⟨⟨?_, fun j D h => (hS j D h).1⟩, fun j D h => (hS j D h).2, ?_, ?_, ?_⟩
  · rcases hw with h | ⟨md, H, m, h, -, hb⟩
    · rw [h] at hF; intro D hD; exact bootStage_img C (preCreate_bootStage (hF D hD))
    · rw [h] at hF; exact hF hb
  · intro h; apply hdb; simpa using h
  · intro j hj; simp at hj; subst hj; exact Skel.Model.dbOK_zero _
  · intro k hk; rw [hR] at hk; cases hk

/-- **A5, `IF_removed.law`** (I-F; `bootstrap.go:302-320`): no backend after the removal, the received images kept. -/
theorem skelK_IF_removed (cl : Cluster) : IF_removed.law (skelK (GF := GF) cl) := by
  intro C w d hU
  replace hU := (skelK_armU_iff cl C w d).1 hU
  apply (skelK_armU_iff cl C w (DA.removed d)).2
  obtain ⟨hw, hF, hS, -, -⟩ := hU
  refine ⟨hw, Skel.Model.IF_congr (fun D hD => ?_) hF, hS, rfl, Skel.Model.WDOk_of_none rfl rfl⟩
  exfalso
  rcases hD with h | h <;> simp [DA.removed] at h

/-- **A6, `IF_discard.law`** (I-F at `w = none`; `bootstrap.go:89-96`, `unsaved.go:105-120`): with no backend and no
pending commit, arm `U` holds with no WAL. -/
theorem skelK_IF_discard (cl : Cluster) : IF_discard.law (skelK (GF := GF) cl) := by
  intro C w d hU hdb hpend
  replace hU := (skelK_armU_iff cl C w d).1 hU
  apply (skelK_armU_iff cl C .none d).2
  obtain ⟨hw, hF, hS, hR, hWD⟩ := hU
  refine ⟨.inl rfl, ?_, hS, hR, Skel.Model.WDOk_unsynced hWD (Skel.Model.not_walSyncedPos_unborn hw) hR⟩
  show ∀ D, durOut skelP (dataAOf d) D → preCreate skelP D
  intro D hD
  exfalso
  rcases hD with h | h
  · simp [hdb] at h
  · simp [hpend] at h

/-- **A7, `IF_open.law`** (I-F, I-B; `bootstrap.go:322-345`): the empty backend `bootstrapBackend` creates is
pre-`Create` (stored index 0, `∅`: `preCreate_dataOf_empty`); an existing one is unchanged. -/
theorem skelK_IF_open (cl : Cluster) : IF_open.law (skelK (GF := GF) cl) := by
  intro C w d hU
  replace hU := (skelK_armU_iff cl C w d).1 hU
  apply (skelK_armU_iff cl C w (openStep d)).2
  obtain ⟨hw, hF, hS, hR, hWD⟩ := hU
  cases hdb : d.db with
  | some D0 =>
    have he : openStep d = d := by unfold openStep; rw [hdb]
    rw [he]; exact ⟨hw, hF, hS, hR, hWD⟩
  | none =>
    have he : openStep d = { d with db := .some ∅ } := by unfold openStep; rw [hdb]
    rw [he]
    refine ⟨hw, IF_unborn_of hw hF (fun D hD => ?_), hS, hR, Skel.Model.WDOk_congr hWD rfl rfl⟩
    rcases hD with h | h
    · left
      have : D = dataOf ∅ := by simpa using h.symm
      subst this; exact preCreate_dataOf_empty
    · right; exact .inr h

/-- **A8, `IF_preImage.law`** (I-F, D3-13; `bootstrap.go:118` before `:126`, reset at `:75-96`): at arm `U` with no
WAL every backend held, durable or pending (`member/snap/db` after a crashed first start, data D3-15), is
pre-`Create` (K1's `IF` at `none`, over `durOut`), and through `dataOf` that is `bkPreImageU`
(`preCreate_dataOf`). -/
theorem skelK_IF_preImage (cl : Cluster) : IF_preImage.law (skelK (GF := GF) cl) := by
  intro C d hU D0 hdb
  replace hU := (skelK_armU_iff cl C .none d).1 hU
  obtain ⟨-, hF, -, -, -⟩ := hU
  exact preCreate_dataOf (hF (dataOf D0) (durOut_dataAOf.2 ⟨D0, hdb, rfl⟩))

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
