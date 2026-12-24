/- Allocate the guarded rest half at the caller and frame the two publication shares. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWriterLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.go_etcd_io.etcd.server.v3.storage
open _root_.Perennial.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)


/-- `fresh_callWriter`'s triple with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe`
it is `fresh_callWriter`'s (p2-su-err). -/
abbrev fresh_callWriter.specErr [π : NetProtoGS] (Er : GoInterface → IProp etcdDistGF) (lw γl : GName)
    (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF) : Prop :=
  let R := member c d bl i a
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS etcdDistGF := atCtx L
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp etcdDistGF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  γr.raft = ⟨{ (memberDataNU c d bl i).γ with reg := γr.raft.raft.reg }, [], W64 0⟩ → kvPin (memberDataNU c d bl i).γ γr.kv →
  R.cfgOk cfg → (R.FD L).cl = γ.cl → bootFreshOk cfg U γ →
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (∃ H : http.HttpNet etcdDistGF, bootNetOk H cfg U) ∗
      srvRaftLogInv γr.raft ∗ (crLink γr lw k0 γl).B ∗
      dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ gr : GName, freshRestCold gr ∗ dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
          (bv : bootstrappedRaft) (bkl h ss be : Loc),
        b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
        ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
        bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ (R.FD L).finU γd bkl be (crLink γr lw k0 γl) Ir cfg ∗
        (R.FD L).isDataStoreO γd ∗ freshWalkRows (memberDataNU c d bl i) (image c d bl) sameImage
          ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L γd bkl lw γl gr γr γkv k0 Ir cfg (seamLbStar c d i L) true ∗ (R.FD L).snapU γd ss ∗
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        (R.FW L).walHandleU γw h ∗
        walAbsU γw (1 : Qp).half
          (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
        snapAvailR γa 0) }}

/-- `fresh_callWriter.specErr` from the walk at every rest half `gr` (p2-su-err). -/
theorem fresh_callWriter_ofWalk [π : NetProtoGS] (Er : GoInterface → IProp etcdDistGF) (lw γl : GName)
    (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWalk : ∀ gr : GName, bootstrap.specFreshErr Er (memberFreshWriter c d bl i a lw γl gr γkv) L) :
    fresh_callWriter.specErr c d bl i a Er lw γl γkv L := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : GooseLocalGS etcdDistGF := atCtx L
  haveI hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  haveI hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  delta fresh_callWriter.specErr
  intro R cfg U γ N γr k0 Ir γw γd γc γt γa γp γs d0 hra hkv hcfg hcl hok
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  have hFD : R.FD L = FDB (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) := rfl
  simp only [hFD, FDB, RHf]
  iintro %Φ ⟨#Hpkg, Htok, Hpure, #Hzlg, Hfg, Hev, #Hro, Hrauth, #Htp, #Hnet,
    #Hlog, HLB, Hlw, HIr, Hws, Hds, #Hmi, Hbp⟩ HΦ
  ihave #Hlb : srvRLogLb γr.raft [] $$ []
  · ihave #Hlog' := Hlog
    iunfold srvRaftLogInv at Hlog'
    icases Hlog' with ⟨-, -, #Hlb, -⟩
    iexact Hlb
  have hsp := dghostVar_split (GF := etcdDistGF) lw (none : Option SrvLate)
    (DFrac.own (1 : Qp).half.half) (DFrac.own (1 : Qp).half.half)
  rw [DFrac.op_own, Qp.half_add_half] at hsp
  icases hsp $$ Hlw with ⟨Hlw, HlwPub⟩
  imod (freshRestCold_alloc (GF := etcdDistGF)) with ⟨%gr, Hcold, HcoldPub⟩
  have hW := hWalk gr
    cfg U γ N (freshWalkLink L lw γl gr γr k0) γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl hok
  simp only [memberFreshWriter, freshWalkData, freshWalkLink, FDB, RHf] at hW
  iapply hW $$ [Htok Hpure Hfg Hev Hrauth HLB Hcold Hlw HIr Hws Hds Hbp]
  · iframe Hpkg Htok Hpure Hzlg Hfg Hev Hro Hrauth Htp Hnet Hlog Hlb HLB Hcold Hlw HIr Hws Hds Hmi Hbp
    ipureintro; exact ⟨True.intro, hra, hkv⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  iapply HΦ
  iframe Htok
  icases Hpost with (Herr | ⟨%Herr, Hpost⟩)
  · ileft; iexact Herr
  iright
  isplitr; · ipureintro; exact Herr
  iexists gr
  iframe HcoldPub HlwPub
  iExactEq Hpost; rfl

theorem fresh_callWriter [π : NetProtoGS] (lw γl : GName) (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) :
  let R := member c d bl i a
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS etcdDistGF := atCtx L
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp etcdDistGF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  γr.raft = ⟨{ (memberDataNU c d bl i).γ with reg := γr.raft.raft.reg }, [], W64 0⟩ → kvPin (memberDataNU c d bl i).γ γr.kv →
  R.cfgOk cfg → (R.FD L).cl = γ.cl → bootFreshOk cfg U γ →
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (∃ H : http.HttpNet etcdDistGF, bootNetOk H cfg U) ∗
      srvRaftLogInv γr.raft ∗ (crLink γr lw k0 γl).B ∗
      dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        ∃ gr : GName, freshRestCold gr ∗ dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
        ∃ (bs : bootstrappedServer) (sto : bootstrappedStorage) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
          (bv : bootstrappedRaft) (bkl h ss be : Loc),
        b ↦ bs ∗ bs.storage' ↦ sto ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗ bs.raft' ↦ bv ∗
        ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h ∧ bs.ss' = ss ∧ bootGo.membersOk cfg U⌝ ∗ transport.peerRtOk bs.prt' ∗
        bootRaftRows cfg U γ bv ∗ bootClusterRows cfg U bc ∗ clusterBeOnU bc.cl' be (membership.memUrls (bootGo.memMap U cfg.InitialClusterToken')) ∗ (R.FD L).finU γd bkl be (crLink γr lw k0 γl) Ir cfg ∗
        (R.FD L).isDataStoreO γd ∗ freshWalkRows (memberDataNU c d bl i) (image c d bl) sameImage
          ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L γd bkl lw γl gr γr γkv k0 Ir cfg (seamLbStar c d i L) true ∗ (R.FD L).snapU γd ss ∗
        snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗
        (R.FW L).walHandleU γw h ∗
        walAbsU γw (1 : Qp).half
          (.made (walMetaEnc (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken')) [] 0) ∗
        snapAvailR γa 0) }} :=
  fresh_callWriter_ofWalk c d bl i a errNe lw γl γkv L ht hb
    (fun gr => fresh_walkWriter c d bl i a lw γl gr γkv L hL ht hb)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
