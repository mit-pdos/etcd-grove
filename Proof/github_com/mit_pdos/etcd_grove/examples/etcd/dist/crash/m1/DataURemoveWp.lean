/- Lean-first (no Rocq counterpart).

**Milestone 1, row D2 at the realization `FDU`**: `dataU.removeBackendDurably.wp_proof`, split out of
`DataURemove.lean` (name and statement unchanged) so that the latter's body lemmas stay in the defs tier (CLAUDE.md,
"Import tiers": `DataUTouchS.lean`'s spine lenders use them). See `DataURemove.lean`'s header.

Proof tier: `removeBackendDurably.spec` taken as a hypothesis. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust (DataPh dataDirs dataDbFirst dataSnapsB dataView dataFirstTie dataGoneTie dataMkDur
  dataLeftHA dataMsTie dataSubRowA)

/-! ## Row D2 at the realization `FDU` -/

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **Row D2: `removeBackendDurably(cfg)` at the boot-stage data store** (`skel/Specs/BootOps.lean`'s
`dataU.removeBackendDurably.spec` at `FDU`; `bootstrap.go:302-320` at the fork `ffcd2bf6e`): the client's update
`d ↦ d.removed`, committed after the call's directory fsync (`:314`), over the low-level `removeBackendDurably.spec`
(the callee's proof, `Proof/go_etcd_io/etcd/server/v3/etcdserver/removeBackendDurably.lean`). The store at the
configuration's data directory (`hdd`); the file system's no-error premise and the directory's length bound are the
store's (`dataStoreInvU`). Code's side is in the `dataDirs` arm (`dataRemoveFx_wp`, the row naming `member/snap` by
`snapU`'s pin) or the spine arm (`dataRemoveFS_wp`). -/
theorem dataU.removeBackendDurably.wp_proof [go.BasicIntoValInj] (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir')
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
      EtcdGrove.removeBackendDurably.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.removeBackendDurably.spec (FDU c imgF p lim L) cfg := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd ss Q
  simp only [FDU]
  generalize imgF L = img
  iintro %Φ ⟨#Hpkg, #Hz, Hst, #Hsnap, Hau⟩ HΦ
  iunfold isDataStoreUS at Hst
  icases Hst with ⟨%g, %hg, #Hs, Hpre⟩
  ihave #Hsnap' := Hsnap
  iunfold snapU at Hsnap'
  icases Hsnap' with ⟨%g', %hg', -, -, %γk, #Hpin, -⟩
  have hgg := gnAt_agree hg hg'
  subst hgg
  iunfold dataCodePreUS at Hpre
  icases Hpre with ⟨(⟨%x, -, Hfx⟩ | Hfs), Hfin, Hct, Hcq, Hrm, Hwc⟩
  · -- the `dataDirs` arm: the row names `member/snap` (the snapshotter's pin), then the arm's triple
    iapply (dataRemoveFxPin_wp hspec c img g γd cfg hdd x γk Q) $$ [Hfx Hwc Hau]
    · iframe Hpkg Hz Hs Hpin Hfx Hwc Hau
    · inext
      iintro %err ⟨%he, ⟨%x', %hx', Hfx'⟩, Hwc, HQ⟩
      iapply HΦ
      isplitr; · ipureintro; exact he
      iframe HQ Hsnap
      iunfold isDataStoreUS
      iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs
      iunfold dataCodePreUS
      iframe Hfin Hct Hcq Hrm Hwc
      ileft; iexists x'; iframe Hfx'; ipureintro; exact hx'
  · -- the spine arm
    iapply (dataRemoveFS_wp hspec c img g γd γk cfg hdd Q _) $$ [Hfs Hwc Hau]
    · iframe Hpkg Hz Hs Hpin Hfs Hwc Hau
    · inext
      iintro %err ⟨%he, Hfs', Hwc, HQ⟩
      iapply HΦ
      isplitr; · ipureintro; exact he
      iframe HQ Hsnap
      iunfold isDataStoreUS
      iexists g
      isplitr; · ipureintro; exact hg
      iframe Hs
      iunfold dataCodePreUS
      iframe Hfin Hct Hcq Hrm Hwc
      iright; iexact Hfs'

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
