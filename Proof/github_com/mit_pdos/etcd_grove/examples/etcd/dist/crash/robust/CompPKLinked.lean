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

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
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
theorem compWalA_first_holds (cl : DataClF etcdDistGF) (id : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF) :
    compWalA_first.law cfg
      (compPK cl (compWalAOf cfg.DataDir') id cfg.DataDir' rows Bt BtF srvK SW SW') :=
  fun _ _ h1 h2 => ⟨h1, h2⟩

/-- `compWalA_crash.law` at `compWalAOf`: the crash's new WAL names change only the area's `W`; its roots, root and
directory are kept. -/
theorem compWalA_crash_holds (cl : DataClF etcdDistGF) (id : w64) (dd : GoString)
    (rows : GooseLocalGS etcdDistGF → ImgRowsK etcdDistGF)
    (Bt : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (BtF : GooseLocalGS etcdDistGF → IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs →
      SrvRaft → w64 → Nat → (w64 → List GoString) → List (List w8) → IProp etcdDistGF)
    (srvK : GooseLocalGS etcdDistGF → CompN → CompRN etcdDistGF → IProp etcdDistGF)
    (SW SW' : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF) :
    compWalA_crash.law (compPK cl (compWalAOf dd) id dd rows Bt BtF srvK SW SW') :=
  fun _ _ _ _ h _ => h

/-- **M5 W1: `I_comp_lawsPK` at the member's WAL area** (`walA := compWalAOf`), with `compWalA_first.law`,
`compWalA_crash.law`, raft's crash law (`rnDurK_crash_law_holds`) and the boot log's marshalling (the linked
`proto.wp_MarshalBootConfChange` with `StartOk`'s wire facts) discharged. Every other hypothesis is
`I_comp_lawsPK`'s. -/
theorem I_comp_lawsPK1 (Wc : WalA etcdDistGF → GName → GName → GName → Perennial.EtcdGrove.Robust.WalRPh → WalAbs →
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
    (hW : walBootR.law (compRP Wc Dc))
    (hD : dataBootR.law (compRP Wc Dc)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hM : memBootR.law (compRP Wc Dc) (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hSC : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (w : DirImage),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.crashed w))
    (hSCF : ∀ (L : GooseLocalGS etcdDistGF) (cN : DataN) (n : CompRN etcdDistGF) (cs : List (List w8)),
      NewServer.specCaseCompE (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
        (compK (hG := ⟨G, atCtx L⟩) cN n (rows L) (Bt L) (BtF L) (SW L) (SW' L)) (.fresh cs))
    (hBt : ∀ L : GooseLocalGS etcdDistGF, bootRestartK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (Bt L))
    (hBtF : ∀ L : GooseLocalGS etcdDistGF, bootFirstK.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (BtF L))
    (hSWA : compSWAlloc.law (memberClD c d boot) (memberIdD d i) srvK SW)
    (hS : compSrvCrash.law (memberClD c d boot) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hKB : compKBRows.law (memberClD c d boot) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hSB : compSrvBorn.law (memberClD c d boot) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hPR : compCrashPreRaft.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    (hok : MemberDiskI.StartOk c d boot) (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    -- (#92 item 4, E's OK #84 7576504844) `cl`'s pre-birth class; mvcc's names law is discharged below (linked)
    (hPC : compPreCreate.law (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir'
      rows Bt BtF srvK SW SW'))
    -- (T6 premise, coordinator-E #84 7583160309) the data rows before `newRaftNode` (owner M5)
    (hKP : compKBRowsPre.law (memberClD c d boot) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW'))
    -- (S0 lazy tie, coordinator-E #84 7587415329) raft's boot law, crash form (owner d4 law3 lead: `raftBootFixC_law`)
    (hBF : ∀ L0 : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L0⟩;
      letI : CrashGS etcdDistGF := (atCtx L0).goose_crashGS; raftBootFixC.law (GF := etcdDistGF))
    -- (finding 9 (a), coordinator-E #84 7584437000) a not-born member's crash after `newRaftNode` (owner F12 lead, M5)
    -- (#99 walx, 2026-12-19) the corruption checks (`newServerR/F_of_specCaseComp`'s)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨(memberClD c d boot).γ, [], W64 0⟩
          (c.view false).kv))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames),
        v3rpc.memberOf ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨(memberClD c d boot).γ, [], W64 0⟩ (c.view false).kv γr
            (mvcc.api.mvccReaders E.γ 1) h)
    (hCL : compCrashLent.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
      (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
        SW SW')) :
    MemberDiskI.Laws
      (I_compD c d boot i
        (compPK cl (compWalAOf (memberCfgD d i).DataDir') (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK
          SW SW'))
      c d boot i :=
  I_comp_lawsPK Wc Dc c d boot i cl (compWalAOf (memberCfgD d i).DataDir') rows Bt BtF srvK SW SW' hW hD hM hSC hSCF
    hBt hBtF hSWA hS hKB (fun L => rnDurK_crash_law_holds (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) hSB hPR
    (compWalA_crash_holds cl (memberIdD d i) (memberCfgD d i).DataDir' rows Bt BtF srvK SW SW')
    hok Hd Hcls Henv Hfips hb
    (compWalA_first_holds cl (memberIdD d i) (memberCfgD d i) rows Bt BtF srvK SW SW')
    (fun L => bootMarshal_of_spec (hG := ⟨G, atCtx L⟩)
      (proto.wp_MarshalBootConfChange (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) _ _ _ hok.2.2.wire)
    hPC mvcc.api.mvccApi_names_nonempty_law_holds hKP hBF hCC hPeers hStore hCL

end compPK1

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
