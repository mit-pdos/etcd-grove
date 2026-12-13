/- Lean-first (no Rocq counterpart).

**The born store's boot operations at `FDB`** (Data/K1 lead 22; I-F, I-B; T1's assignment #92 7665628331): the
`DataUI` laws of `skel/Specs/BootOps.lean` that the fresh-start walk (W02) takes of the data store, at the born store's
realization `FDB` (`DataBornFreshUI.lean`, agy-1's step 3), each over the representation-level triple of the born store
(`DataBornTouch.lean`, `DataBornRemove.lean`, ...).

* `dataU.touchData_holdsB`: `TouchDirAll(cfg.DataDir)` (`bootstrap.go:63`) over `dataBornTouchData_wp`: the pre-open
  handle `isDataStoreUB` in, the same handle back on success (no abstract change), a printable error otherwise.

Defs tier: theorems over the Go calls that take their callees' specs as hypotheses (as `DataUTouchS.lean`'s
`dataU.touchData_holds` at `FDU`); no `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornTouch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI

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

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
