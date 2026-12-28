/-
**The #99 premises, proved** (#99 gate (C), 2026-12-19): `corruptLinks.law` (`CorruptLaws.lean`) from the linked adapter
laws (`CorruptionCheckerAdapterLinked.lean`), the server Link's `InitialCheck` and `CompactHashCheck` and mvcc's API laws
(the narrowed mux law, `raftMuxL_holds`, its third field until the #99 gate, 2026-12-20). The landing gate:
the dist boot theorems' `distCorruptLinks.law` is discharged by it (`Skel.distCorruptLinks_law_holds`,
`crash/m1/DistCorruptLinksLinked.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapterLinked
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [HasExt idIssueExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
variable [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions]

/-- **The corruption checks' laws hold** (`corruptChecks.law`). -/
theorem corruptChecks_law_holds : corruptChecks.law (GF := GF) (hG := hG) :=
  ⟨adapterHash_law_holds, adapterPeer_law_holds, adapterRead_law_holds, corruptionChecker.wp_InitialCheck,
    mvcc.api.mvccApi_persistent_law_holds, mvcc.api.mvccApi_mvccState_reachable_law_holds,
    mvcc.api.mvccApi_mvccReaders_split_law_holds⟩

/-- **The #99 premises hold** (`corruptLinks.law`): THE LANDING GATE's discharge. -/
theorem corruptLinks_law_holds : corruptLinks.law (GF := GF) (hG := hG) :=
  ⟨corruptChecks_law_holds, corruptionChecker.wp_CompactHashCheck⟩

end Perennial.EtcdGrove.CorruptionCheck

end
