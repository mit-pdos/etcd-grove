/-
**The adapter laws, linked** (#99, 2026-12-19): `adapterHash.law` and `adapterRead.law`
(`CorruptionCheckerAdapter.lean`) from their `_of` lemmas (`CorruptionCheckerAdapterOf.lean`) and the server's
linked results. (#99 gate (C), 2026-12-19) `adapterPeer.law` too, over the linked `hasherAdapter.PeerHashByRev`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapterOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem adapterHash_law_holds : adapterHash.law (GF := GF) :=
  adapterHash.law_of EtcdServer.wp_MemberID hasherAdapter.wp_ReqTimeout

theorem adapterRead_law_holds : adapterRead.law (GF := GF) :=
  adapterRead.law_of EtcdServer.wp_LinearizableReadNotify

theorem adapterPeer_law_holds [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions] :
    adapterPeer.law (GF := GF) :=
  adapterPeer.law_of hasherAdapter.wp_PeerHashByRev

end Perennial.EtcdGrove.CorruptionCheck

end
