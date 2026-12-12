/- Lean-first (no Rocq counterpart).

**Milestone 1, the data store's snapshotter law (row D4's `dataU.snapIs.law`; etcd-grove-d4 hSC, 2026-12-11).** The
snapshotter handle `snapU` the store gives at `bootstrapSnapshot` (`DataU.lean`) holds `snap.isSnapshotter` at the
member's snapshot directory (`bootstrap.go:285`, `snap.New(cfg.Logger, cfg.SnapDir())` at the fork `ffcd2bf6e`), and is
persistent, so the law keeps it.

Defs tier: a law over the realization; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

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
theorem dataU.snapIs_holds (c : DataNU) (imgF : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataU.snapIs.law (FDU c imgF p lim L) cfg := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd ss
  simp only [FDU]
  generalize imgF L = img
  iintro #H
  iframe H
  iunfold snapU at H
  icases H with ⟨%g, -, -, #Hs, -⟩
  rw [← hdd]
  imodintro
  iexact Hs

end law

section path
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The snapshot directory's path at a crashed first start's durable spine, on demand** (D4b; for D2's
`removeBackendDurably` and D3 in the spine arm, `dataFirstLeftU`/`dataCodeFSU`): the data directory `dd` is a root
`jd` of `R` (so its path at `DFrac.discard` is free, from the roots' well-formedness its path claim records), and the
spine's discarded claims on `member` and `snap` (`osSpineDur`, a crash's `crashK.osNames_persist`) extend it to
`member/snap` (`config.snapDirOf dd`, `bootstrap.go:242`'s `cfg.SnapDir()`). Code's path claim on `dd` is kept whole. -/
theorem dataSnapPathU (R : Roots) (dd : GoString) (dq : DFrac) (jd js : Ino)
    (hr : (dd, jd) ∈ R) (hcl : cleanAbsPath dd) :
    ⊢ osPathS (GF := GF) R dd dq jd -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      osPathS R dd dq jd ∗ osPathS R (config.snapDirOf dd) DFrac.discard js := by
  simp only [osSpineDur_cons, osSpineDur_nil]
  rw [show config.snapDirOf dd = child (child dd go!"member") go!"snap" from
      config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
  iintro Hp Hs
  iunfold osPathS at Hp
  icases Hp with ⟨%r, %j0, %cs, %hp, Hsp⟩
  have hR := hp.1
  isplitl [Hsp]
  · iunfold osPathS; iexists r, j0, cs; iframe Hsp; ipureintro; exact hp
  icases Hs with ⟨%h1, %J1, #Hn1, %hc1, -, %h2, %J2, #Hn2, %hc2, -, %he⟩
  subst he
  ihave Hd : osPathS R dd DFrac.discard jd $$ []
  · unfold osPathS
    iexists dd, jd, []
    rw [osSpine_nil]
    ipureintro
    exact ⟨⟨hR, hr, by simp, by simp [joinPath]⟩, rfl⟩
  ihave Hm := Fs.osPathS_child R dd go!"member" DFrac.discard jd J1 h1 (by unfold NameOk; decide) hc1 $$ Hd Hn1
  ihave Hsn := Fs.osPathS_child R (child dd go!"member") go!"snap" DFrac.discard J1 J2 h2
    (by unfold NameOk; decide) hc2 $$ Hm Hn2
  iexact Hsn

end path

end Skel
end etcd_dist
end EtcdGrove
end Perennial
