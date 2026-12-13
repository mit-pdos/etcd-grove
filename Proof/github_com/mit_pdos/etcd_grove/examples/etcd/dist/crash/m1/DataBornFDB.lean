/- Lean-first (no Rocq counterpart).

**The born store's boot operations at `FDB`** (Data/K1 lead 22; I-F, I-B; T1's assignment #92 7665628331): the
`DataUI` laws of `skel/Specs/BootOps.lean` that the fresh-start walk (W02) takes of the data store, at the born store's
realization `FDB` (`DataBornFreshUI.lean`, agy-1's step 3), each over the representation-level triple of the born store
(`DataBornTouch.lean`, `DataBornRemove.lean`, ...).

* `dataU.touchData_holdsB`: `TouchDirAll(cfg.DataDir)` (`bootstrap.go:63`) over `dataBornTouchData_wp`: the pre-open
  handle `isDataStoreUB` in, the same handle back on success (no abstract change), a printable error otherwise.
* `dataU.removeBackendDurably_holdsB`: `removeBackendDurably(cfg)` (`bootstrap.go:93`) over `dataBornRemove_wp` and
  `FDB.snapU := snapUB c L`, committing `d ↦ d.removed` at `FDB.M = dataMB`.

Defs tier: theorems over the Go calls that take their callees' specs as hypotheses (as `DataUTouchS.lean`'s
`dataU.touchData_holds` at `FDU`); no `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`dataU.touchData.spec` at the born store's realization `FDB`** (I-F, I-B; `bootstrap.go:63`, W02's D53): the
pre-open handle `isDataStoreUB` (the store pinned to `γd`, code's view at `rest none none`) is `CodeDB` at the pin's
floor name; `dataBornTouchData_wp` probes the data directory under the rest arm's window and gives `CodeDB` back, at a
generation whose names the store's invariant ties to the same floor name (`gnAtB`), so the handle is back
(`isDataStoreUD = isDataStoreUB` at `FDB`). On an error, nothing but the error's printability (the spec's error arm). -/
theorem dataU.touchData_holdsB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.touchData.spec (FDB c img eqD p L) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  wp_apply (dataBornTouchData_wp L hT c img eqD γd γf (walLbF (P := skelP) walOf γf) cfg hdd) $$ [Hv]
    as %err ⟨Hc, Her⟩
  · try iframe Hpkg Hz
    try iframe #
    iunfold CodeDB
    iexists g
    iframe Hs Hv
  iunfold CodeDB at Hc
  icases Hc with ⟨%g', #Hs', Hv'⟩
  ihave #Hs2 := Hs'
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨-, %hst, -⟩
  iapply HΦ
  icases Her with (⟨%he, Hfe⟩ | %he)
  · iright
    isplitr; · ipureintro; exact he
    iexact Hfe
  · ileft
    isplitr; · ipureintro; exact he
    iunfold isDataStoreUB
    iexists γf, g'
    iframe Hpin Hs' Hv'
    ipureintro; exact hst.1

theorem dataMB_sub : dataMB ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro x hx
  obtain ⟨hx1, -⟩ := Iris.Std.LawfulSet.mem_diff.1 hx
  obtain ⟨-, hx3⟩ := Iris.Std.LawfulSet.mem_diff.1 hx1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, hx3⟩

/-- **`dataU.removeBackendDurably.spec` at the born store's realization `FDB`** (I-F, I-B; `bootstrap.go:93`, W02):
from `FDB.isDataStoreUS` (`isDataStoreUB`) and `FDB.snapU` (`snapUB`), equates `(γf, g)` via `bornPinD_agree` /
`gnAtB_agree` and applies `dataBornRemove_wp` at `FDB.M = dataMB` under `FsNoErrOn (backendPathsOf c.dd)`, returning
both handles and the committed update `d ↦ d.removed`. -/
theorem dataU.removeBackendDurably_holdsB (c : DataNU)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hne : FsNoErrOn (backendPathsOf c.dd))
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; EtcdGrove.removeBackendDurably.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.removeBackendDurably.spec (FDB c img eqD p L) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd ss Q
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, Hst, Hsn, Hau⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', %hw0⟩, #HB0, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  wp_apply (dataBornRemove_wp L hspec c img eqD g γd γf (walLbF (P := skelP) walOf γf) w0 hw0 cfg hdd hne dataMB
      dataMB_sub Q) $$ [Hv Hq Hau] as %err ⟨%he, Hv, ⟨%R', %q', #HpR', Hq'⟩, HQ⟩
  · try iframe #
    iframe Hv Hau
    iexists q; iframe Hq
  iapply HΦ
  isplitr; · ipureintro; exact he
  isplitl [Hv]
  · iunfold isDataStoreUB
    iexists γf, g
    iframe Hpin Hs Hv
    ipureintro; exact hg
  iframe HQ
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact ⟨hg, hw0⟩
  iunfold snapHB
  iexists R', q'
  iframe HpR' Hq' Hss

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
