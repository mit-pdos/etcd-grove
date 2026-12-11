/- Lean-first (no Rocq counterpart).

**Milestone 1, the data store's snapshotter law (row D4's `dataU.snapIs.law`; etcd-grove-d4 hSC, 2026-12-11).** The
snapshotter handle `snapU` the store gives at `bootstrapSnapshot` (`DataU.lean`) holds `snap.isSnapshotter` at the
member's snapshot directory (`bootstrap.go:285`, `snap.New(cfg.Logger, cfg.SnapDir())` at the fork `ffcd2bf6e`), and is
persistent, so the law keeps it.

Defs tier: a law over the realization; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend

section law
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **`dataU.snapIs.law` at the realization `FDU`** (row D4): `snapU` holds the snapshotter at `snapDirOf c.dd`, the
configuration's (`c.dd = cfg.DataDir'`), and is persistent. -/
theorem dataU.snapIs_holds (c : DataNU) (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.snapIs.law (FDU c p lim L) cfg := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd ss
  simp only [FDU]
  iintro #H
  iframe H
  iunfold snapU at H
  icases H with ⟨%g, -, -, #Hs, -⟩
  rw [← hdd]
  imodintro
  iexact Hs

end law

end Skel
end etcd_dist
end EtcdGrove
end Perennial
