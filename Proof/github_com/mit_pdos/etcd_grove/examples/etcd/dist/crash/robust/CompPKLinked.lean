/- Lean-first (no Rocq counterpart).

**M5, #92 item 3, W1** (etcd-grove-d4, 2026-12-10, branch `robust-m5bulk/2026-12-10`): `I_comp_lawsPK`
(`RestartGlue.lean`) with the member's WAL area fixed and four more of its hypotheses discharged:
- `walA := compWalAOf dd`: an area is the member's iff its root is one of its roots and its WAL directory is
  `srvWalDirOf dd`, the geometry the configuration fixes. At it `compWalA_first.law` (`compWalA_first_holds`) and
  `compWalA_crash.law` (`compWalA_crash_holds`: a crash's new WAL names keep the area's roots and paths) are pure;
- `hR`: raft's crash law, proved (`rnDurK_crash_law_holds`, `InvWalCrashLaws.lean`);
- `hm`: the boot log's marshalling, from the linked `proto.wp_MarshalBootConfChange` and the bootstrap log's wire
  facts (`Hbf.wire`, from `StartOk`), as `I_slot_boot` gets it.
The other hypotheses stay `I_comp_lawsPK`'s (owners in `SCAFFOLD.md`). A linking module: it applies a linked result
(`proto.wp_MarshalBootConfChange`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.google_golang_org.protobuf.proto.MarshalBootConfChangeLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashLaws
public import Proof.go_etcd_io.raft.v3.BootMarshal
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ApiResults

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur DiskImage WalAbs DataAbs absOf DataN DataCl DataG walRepC walStore
  walStoreN walSaved dataBorn dataIdle dataCarry isDataStore)

section compPK1

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The member's WAL area** (M5, `CompP.walA` at `compPK`): an area whose root is one of its roots and whose WAL
directory is the data directory `dd`'s (`srvWalDirOf dd`). The generation is not read: the area's geometry is the
configuration's. -/
def compWalAOf (dd : GoString) : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop :=
  fun _ a => (a.r, a.jr) ∈ a.R ∧ a.dir = srvWalDirOf dd

/-- `compWalA_first.law` at `compWalAOf` (its premises are the area's membership, word for word). -/
theorem compWalA_first_holds (C : MemberCl) (cl : DataClF etcdDistGF) (id : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF)) :
    compWalA_first.law cfg
      (compPK C cl (compWalAOf cfg.DataDir') id cfg.DataDir' rows Bt BtF srvK SW SW' Ln) :=
  fun _ _ h1 h2 => ⟨h1, h2⟩

/-- `compWalA_crash.law` at `compWalAOf`: the crash's new WAL names change only the area's `W`; its roots, root and
directory are kept. -/
theorem compWalA_crash_holds (C : MemberCl) (cl : DataClF etcdDistGF) (id : w64) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF)) :
    compWalA_crash.law (compPK C cl (compWalAOf dd) id dd rows Bt BtF srvK SW SW' Ln) :=
  fun _ _ _ _ h _ => h

/-- **M5 W1: `I_comp_lawsPK` at the member's WAL area** (`walA := compWalAOf`), with `compWalA_first.law`,
`compWalA_crash.law`, raft's crash law (`rnDurK_crash_law_holds`) and the boot log's marshalling (the linked
`proto.wp_MarshalBootConfChange` with `StartOk`'s wire facts) discharged. Every other hypothesis is
`I_comp_lawsPK`'s. -/
theorem I_comp_lawsPK1 (Wc : WalA etcdDistGF → GName → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs →
    IProp etcdDistGF)
    (Dc : DataN → DataG → GName → DataAbs → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (cl : DataClF etcdDistGF)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    -- (#92 S2) the restart image's directory row, what a (lent) restart's stop keeps (`compK`'s `RDr`)
    (RDr : GooseLocalGS etcdDistGF → IProp etcdDistGF)
    -- (#92 F12) the first start's lent rows (`compPK`'s `Ln`), at the member's id and data directory
    (Ln : GooseLocalGS etcdDistGF → Option (CompLentK etcdDistGF))
    (hLn : ∀ L Lk, Lk ∈ Ln L → Lk.id = memberIdD d i ∧ Lk.dd = (memberCfgD d i).DataDir')
    -- (#92 F13 (c), P25) the client's image certificate is the member's network one (M5's `cl.imgC`)
    (hImg : ∀ (L : GooseLocalGS etcdDistGF) j D,
      cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) (memberClD c d boot).γ j D)
    (hW : walBootR.law (compRP Wc Dc))
    (hD : dataBootR.law (compRP Wc Dc)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L)
          (SW' L) (RDr L) none) (.crashed w))
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) (memberClD c d boot) N cl n (srvK L) (rows L) (Bt L) (BtF L) (SW L)
          (SW' L) (RDr L) (Ln L)) (.fresh cs))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L))
    (hSWA : compSWAlloc.law (memberClD c d boot) (memberIdD d i) srvK SW Ln)
    -- (#92 7607355847, P1) the slot is persistent (`memBootFK_compPK`'s `hSKp`)
    (hSKp : ∀ L N n, Persistent (srvK L N n))
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    -- (#92 item 4, E's OK #84 7576504844) `cl`'s pre-birth class; mvcc's names law is discharged below (linked)
    (hPC : compPreCreate.law (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir'
      rows Bt BtF srvK SW SW' Ln))
    -- (T6 premise, coordinator-E #84 7583160309) the data rows before `newRaftNode` (owner M5)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    -- (S0 lazy tie, coordinator-E #84 7587415329) raft's boot law, crash form (owner d4 law3 lead: `raftBootFixC_law`)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    -- (finding 9 (a), coordinator-E #84 7584437000) a not-born member's crash after `newRaftNode` (owner F12 lead, M5)
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW' Ln))
    -- (#92 P10 swap T5) `Start` at every start mode (`I_comp_laws`' `hStart`): `I_comp_lawsPK2` passes
    -- `EtcdServer.wp_Start` at `none` and, until `wp_StartL` (`StartLentLinked.lean`), the TEMPORARY `hStartL_tmp`
    (hStart : ∀ (L : GooseLocalGS etcdDistGF) (lent : Option (SrvLent etcdDistGF)),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.Start.spec (GF := etcdDistGF) lent srvStopLeft) :
    MemberDiskI.Laws
      (I_compD c d boot i
        (compPK (memberClD c d boot) cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
          SW SW' Ln))
      c d boot i :=
  I_comp_lawsPK Wc Dc c d boot i cl (compWalAOf (memberCfgD d i).DataDir') rows Bt BtF srvK SW SW' RDr Ln hLn hImg hW hD hM hSC hSCF
    hBt hBtF hSWA hSKp hS hKB (fun L => rnDurK_crash_law_holds (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) hSB hPR
    (compWalA_crash_holds (memberClD c d boot) cl (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW' Ln)
    hok Hd Hcls Henv Hfips hb
    (compWalA_first_holds (memberClD c d boot) cl (memberIdD d i) (memberCfgD d i) rows Bt BtF srvK SW SW' Ln)
    (fun L => bootMarshal_of_spec (hG := ⟨G, atCtx L⟩)
      (proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) _ _ _ hok.2.2.wire)
    hPC mvcc.api.mvccApi_names_nonempty_law_holds hKP hBF hCL hStart

end compPK1

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
