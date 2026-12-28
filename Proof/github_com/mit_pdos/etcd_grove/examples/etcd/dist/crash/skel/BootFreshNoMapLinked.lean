/-
**`bootstrap` at a member's first start with no initial cluster** (`p2-su-mlaw`, 2026-12-24): `embed.StartEtcd` passes a nil map and
an empty token when it found the member initialized. A start on a disk that was never born reaches it when a crash tore the first
`Save` (`wal.Unsaved` then does not answer `(true, nil)`): `bootstrap` returns an error a program can read, or ends the process.
`fresh_callWriterRd`'s counterpart. Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWriterErrLinked
public import Proof.go_etcd_io.etcd.server.v3.config.ServerConfig__VerifyBootstrapNoMap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapClusterNoMap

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
section real
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrap(cfg)` at a first start with no initial cluster** (a nil map, `embed.StartEtcd`'s for a member it found
initialized): `bootstrap.specFreshErr` without the rows of the initial cluster; it only fails, with an error `Er` holds of. -/
abbrev bootstrap.specFreshNoMapErr (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) (R : ImgR GF) (L : GooseLocalGS GF) : Prop :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS GF := atCtx L
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp GF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  R.cfgOk cfg → (R.FD L).cl = γ.cl → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → cfg.NewCluster' = true →
  cfg.InitialPeerURLsMap' = null → Fs.DirFits cfg.DataDir' → T cfg.PeerTLSInfo' →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ (R.FD L).openLinkU Lk γr k0 ∗ Lk.B ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗ Er err }}

/-- **From the walk**, at the realization (`bootstrap.specFreshErr_holds`'s). -/
theorem bootstrap.specFreshNoMapErr_holds (R : ImgR GF) (L : GooseLocalGS GF) (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (E Er : GoInterface → IProp GF) [hPE : ∀ e, Persistent (E e)] (hA : ErrAny (hG := ⟨G, atCtx L⟩) Er)
    (hClusN : bootstrapCluster.specNoMapErr (hG := ⟨G, atCtx L⟩) Er)
    (h : walkF.hypsErr T E Er R L) : bootstrap.specFreshNoMapErr T Er R L := by
  intro _ _ cfg γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl Hwd Hnew Hmap Hfits HT
  have hw := h.wh γw
  rw [← hw]
  letI : MemStorReg GF := ⟨γ.reg⟩
  exact bootstrap.wp_proofFreshWalkNoMapErr (hG := ⟨G, atCtx L⟩) T E Er (hA := hA) (h.callees γ.reg) cfg γ N Lk γr k0 Ir R.K (RHf R L γw γp γs) (R.U L γw) R.cl R.id
    γw γd γc γt γa d0 (R.FW L) (R.FD L) (h.ex cfg hcfg) (h.un cfg hcfg) (h.dis cfg hcfg) (h.cr cfg hcfg)
    (h.bh cfg hcfg) (h.dwh cfg hcfg) (h.oh cfg hcfg) (h.rm cfg hcfg)
    (h.bb cfg hcfg) (h.sn cfg hcfg) (h.td cfg hcfg) (h.tm cfg hcfg) (h.fin cfg hcfg) h.close (h.snapIs cfg hcfg) h.em h.di h.op h.pi h.wn h.cert h.cmk h.mW h.mD hcl
    hClusN Hnew Hmap Hfits Hwd HT

end real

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

/-- `fresh_callWriter.specErr` with no initial cluster: `bootstrap` only fails. -/
abbrev fresh_callWriter.specNoMapErr [π : NetProtoGS] (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp etcdDistGF) (lw γl : GName)
    (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF) : Prop :=
  let R := member c d bl i a
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- the generation's local state for the triple is `atCtx L` (`L` itself is a local instance: shadowed here)
  letI : GooseLocalGS etcdDistGF := atCtx L
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (N : Nat)
    (γr : ReadNames) (k0 : Nat) (Ir : backend.BNames → IProp etcdDistGF) (γw γd γc γt γa γp γs : GName) (d0 : DA),
  γr.raft = ⟨{ (memberDataNU c d bl i).γ with reg := γr.raft.raft.reg }, [], W64 0⟩ → kvPin (memberDataNU c d bl i).γ γr.kv →
  R.cfgOk cfg → (R.FD L).cl = γ.cl → cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' → cfg.NewCluster' = true →
  cfg.InitialPeerURLsMap' = null → Fs.DirFits cfg.DataDir' → T cfg.PeerTLSInfo' →
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ threadTok ∗
      ⌜bootCfgOk cfg ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk ∧ storage.snapOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := etcdDistGF)⌝ ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      srvTermPos γ.cl ∗ srvRaftLogInv γr.raft ∗ (crLink γr lw k0 γl).B ∗
      dghostVar lw (DFrac.own (1 : Qp).half) (none : Option SrvLate) ∗
      (∀ γB : backend.BNames, Ir γB) ∗ (R.FW L).walProbeU γw ∗ (R.FD L).isDataStoreU γd ∗
      memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err); threadTok ∗ Er err }}

/-- It from the walk. -/
theorem fresh_callWriter_noMap_ofWalk [π : NetProtoGS] (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp etcdDistGF) (lw γl : GName)
    (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hWalk : ∀ gr : GName, bootstrap.specFreshNoMapErr T Er (memberFreshWriter c d bl i a lw γl gr γkv) L) :
    fresh_callWriter.specNoMapErr c d bl i a T Er lw γl γkv L := by
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : GooseLocalGS etcdDistGF := atCtx L
  haveI hT : ThreadBoundLe etcdDistGF (2 ^ 29) := ⟨by rw [ht]; unfold etcdThreads; omega⟩
  haveI hR : ReceiptBoundLe etcdDistGF (2 ^ 60) := ⟨by unfold etcdSteps at hb; omega⟩
  delta fresh_callWriter.specNoMapErr
  intro R cfg γ N γr k0 Ir γw γd γc γt γa γp γs d0 hra hkv hcfg hcl Hwd Hnew Hmap Hfits HT
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  have hFD : R.FD L = FDB (memberDataNU c d bl i) (image c d bl) sameImage
      ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L (seamLbStar c d i L) := rfl
  simp only [hFD, FDB, RHf]
  iintro %Φ ⟨#Hpkg, Htok, Hpure, #Hzlg, Hfg, Hev, Hrauth, #Htp,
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
    cfg γ N (freshWalkLink L lw γl gr γr k0) γr k0 Ir γw γd γc γt γa γp γs d0 hcfg hcl Hwd Hnew Hmap Hfits HT
  simp only [memberFreshWriter, freshWalkData, freshWalkLink, FDB, RHf] at hW
  iapply hW $$ [Htok Hpure Hfg Hev Hrauth HLB Hcold Hlw HIr Hws Hds Hbp]
  · iframe Hpkg Htok Hpure Hzlg Hfg Hev Hrauth Htp Hlog Hlb HLB Hcold Hlw HIr Hws Hds Hmi Hbp
    ipureintro; exact ⟨True.intro, hra, hkv⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  iapply HΦ
  iframe Htok
  iexact Hpost

/-- **`bootstrap` with no initial cluster fails with an error that can be read.** -/
theorem fresh_callWriterNoMapRd [π : NetProtoGS] (lw γl : GName) (γkv : srvApi.KVSNames) (L : GooseLocalGS etcdDistGF)
    (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)) :
    fresh_callWriter.specNoMapErr c d bl i a transport.tlsNone (errReadable (hG := ⟨G, atCtx L⟩)) lw γl γkv L := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact fresh_callWriter_noMap_ofWalk c d bl i a transport.tlsNone _ lw γl γkv L ht hb
    (fun gr => bootstrap.specFreshNoMapErr_holds _ L transport.tlsNone errReadable errReadable errAny_errReadable
      (bootstrapCluster.wp_proofNoMapErr (hG := ⟨G, atCtx L⟩) errReadable
        (bootstrapNewClusterNoWAL.wp_proofNoMapErr errReadable
          (config.ServerConfig.VerifyBootstrap.wp_proofNoMapErr errReadable
            (config.ServerConfig.hasLocalMember.wp_proofNoMapErr errReadable fmt.wp_ErrorfRd))))
      (fresh_walkHypsRd c d bl i a lw γl gr γkv L hL ht hb hNTT))

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
