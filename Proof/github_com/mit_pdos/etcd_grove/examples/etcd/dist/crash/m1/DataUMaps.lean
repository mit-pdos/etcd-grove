/- Lean-first (no Rocq counterpart).

**Milestone 1, the data component through the maps (row D6's pure part; etcd-grove-d4 hSC, 2026-12-11).** At the
realization's view `skelK cl` (`skel/Maps.lean`, rows B1/B8: `αd = dataAOf`, `bootStage` ↔ stored index 0), the
concrete pre-handover crash relation `dataCrashC` is the skeleton's `dataCrashP` (`dataCrashP_of.law`), the one before
`Finalize`, `dataCrashCU`, its `dataCrashPU` (`dataCrashPU_of.law`, D3-16), and `openStep`'s
empty backend is a boot stage.

Defs tier: lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUBase
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris go_etcd_io.raft.v3

section maps
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A concrete boot stage is K1's through `dataOf` (B8's `bootStage_dataOf`). -/
theorem bootStage_dataOf_of_B {D : backend.Data} (h : bootStageB D) : Skel.Model.bootStage skelP (dataOf D) := by
  rw [bootStage_dataOf]
  show uint.nat (metaIdx D) = 0
  rw [h]; rfl

/-- **Row D6's pure part at the realization's view**: `dataCrashC` gives `dataCrashP` at `skelK cl`. -/
theorem dataCrashP_of_holds (cl : Cluster) : dataCrashP_of.law (skelK (GF := GF) cl) := by
  intro d d' ⟨hs, hr, hp, hD⟩
  refine ⟨?_, ?_, by show (dataAOf d').prov = .none; simp [hp], ?_⟩
  · show (dataAOf d').snaps = (dataAOf d).snaps
    funext j
    simp only [dataAOf_snaps, hs]
  · show (dataAOf d').ren = .none
    simp only [dataAOf_ren, hr]
  · intro D hD'
    have hD'' : Skel.Model.durOut skelP (dataAOf d') D := hD'
    obtain ⟨D0, h0, rfl⟩ := durOut_dataAOf.1 hD''
    rcases hD D0 h0 with hb | ho
    · exact .inl (bootStage_dataOf_of_B hb)
    · exact .inr (durOut_dataAOf.2 ⟨D0, ho, rfl⟩)

/-- (D3-16) **Row D6's pure part before `Finalize`**: `dataCrashCU` gives `dataCrashPU` at `skelK cl`
(`skelK_dataCrashPU_of`; a concrete boot stage is at stored index 0). -/
theorem dataCrashPU_of_holds (cl : Cluster) : dataCrashPU_of.law (skelK (GF := GF) cl) := by
  intro d d' ⟨hs, hr, hp, hD⟩
  refine skelK_dataCrashPU_of cl hs hr hp (fun D0 h0 => ?_)
  rcases hD D0 h0 with ⟨hb, hp⟩ | ho
  · left; refine ⟨?_, hp⟩
    have hb' : metaIdx D0 = W64 0 := hb
    rw [hb']; rfl
  · exact .inr ho

end maps

end Skel
end etcd_dist
end EtcdGrove
end Perennial
