/-
**A deployment member's storage and server for `StartEtcd`, linked** (p2-su-start, 2026-12-25; Lean-first, no Rocq counterpart):
`etcdmain.memberStart.law` and `embed.StartEtcd`'s `hStart` (`crash/robust/MemberStart.lean`) at the member of the crash theorems
(`Stage1.realRGuarded`), on any disk it may find, its errors readable (`errReadable`).

The one hypothesis on Go code is `transport.NewTimeoutTransport.specReadable` (as `X04.newServer_lawE_readable`). The others are those of
`Stage1.liveLaws`: the deployment is well formed and the names of the start are its. Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberDirLendLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerLawReadableLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberStart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLawsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

variable [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- The crash theorems' member. -/
abbrev Stage1.memberI : Robust.MemberDiskI etcdDistGF := ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i)

/-- The laws of the crash theorems' member's parts. -/
theorem Stage1.memberSpecs (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off) :
    (Stage1.realRGuarded (G := G) d π bl c i).Specs :=
  (X04.hypsGuarded_lx c d bl i (Stage1.inputs Stage1.seamsX π bl c d i) Hd hcret hb Henv hlx hprefix hs
    (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) (memberAddrD c d i) true
    (X04.newServerFresh_law_guarded_lx c d bl i (Stage1.inputs Stage1.seamsX π bl c d i) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) Hd hcret hb
      Henv hlx hprefix hs Hfips (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) (memberAddrD c d i) true)).specs

/-- **The member's data directory, lent** (`X04.memberDirLend`) at the crash theorems' member. -/
def Stage1.dirLend (hS : (Stage1.realRGuarded (G := G) d π bl c i).Specs) (Hd : d.WellFormed) :
    Robust.MemberDiskI.DirLend (Stage1.memberI c d bl i) (memberClD c d bl) etcdCQ (memberDataDir (memberNameD d i)) :=
  X04.memberDirLend c d bl i π (Stage1.inputs Stage1.seamsX π bl c d i) hS Hd

/-- **`etcdmain.memberStart.law` holds of the deployment's member** (see the file header). -/
theorem Stage1.memberStart_linked (Addr : IProp etcdDistGF) [Persistent Addr]
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off)
    (L : GooseLocalGS etcdDistGF) (hNTT : transport.NewTimeoutTransport.specReadable (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hL : L.goose_go_local_context = lctx) (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (cv : server.Config) (m : Member) (hm : d.members[i]? = some m) (hcv : cv = configOf d m cv.Cluster') (hh : GoString)
    (r0 : embed.CfgRefs) (lvl : GoString) (pk : etcdmain.StartPick) (hes : pk.es = clusterEntries (d.members.map peerOf))
    (hret : pk.ret = cv.Retention')
    (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir) (γb γm : GName) (ds : MemberDur) (high : List EntryModel) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    etcdmain.memberStart.law (GF := etcdDistGF) (hG := hG)
      (Robust.memberFm (Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd) c d bl i lm d.cfg.auth Addr L cv R qc D γb γm ds high)
      (etcdmain.applyArgs (etcdmain.mainSt0 r0 lvl) (mainArgs { cv with Health' := hh } (d.members.map peerOf))) pk R qc D (errReadable (hG := hG))
      (Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high) :=
  Robust.MemberDiskI.memberStart_of_lawE (Stage1.memberI c d bl i) c d bl i lm d.cfg.auth Addr true L _ (Stage1.dirLend c d bl i (Stage1.memberSpecs c d bl i Hd hcret hb Henv hlx hprefix hs Hfips) Hd)
    (Stage1.liveLaws c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩))).boot
    (fun ds => X04.newServer_lawE_readable c d bl i (Stage1.inputs Stage1.seamsX π bl c d i) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) Hd hcret
      hb Henv hlx hprefix hs Hfips (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) Addr true L hNTT ds)
    Hd hL ht cv m hm hcv hh r0 lvl pk hes hret R qc D γb γm ds high

/-- **`embed.StartEtcd`'s `hStart` holds of the deployment's member** (see the file header). -/
theorem Stage1.serverStart_linked (Addr : IProp etcdDistGF)
    (Hd : d.WellFormed) (hcret : c.γk.cret = cretOf d)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    {lm : lease.Mode} (hlx : leaseModeOk d lm)
    (hprefix : c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps)
    (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (Hfips : crypto.fips140.GodebugFips140Off) (pub backup : Bool)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) (γm : GName) (ds : MemberDur) (high : List EntryModel) (srv : Loc) :
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        Robust.memberBuiltRow (Stage1.memberI c d bl i) c d i lm d.cfg.auth true L γm ds high srv ∗ threadTok }}
      (App (Val (srv @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty @!! go!"Start")) (Val #()))
    {{ RET #(); Robust.memberStartedRow c d i lm d.cfg.auth true (some ((if backup then X04.backupAt c else etcd_dist.server.liveDfAt) L)) pub false L high srv }} := by
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 48 := by unfold etcdSteps at hb; omega
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨hrb⟩
  exact Robust.MemberDiskI.start_of_built (Stage1.memberI c d bl i) c d bl i lm d.cfg.auth true (some (if backup then X04.backupAt c else etcd_dist.server.liveDfAt)) pub false
    (Stage1.liveLaws c d bl i Addr Hd hcret hb Henv hlx hprefix hs Hfips (fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)) pub backup).start L hL hrb γm ds high
    (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; EtcdServer.wp_StartPool (CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)).2)
    (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; by exact EtcdServer.wp_StartL true (fun _ => (CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)).2)) srv

end member

end Perennial.EtcdGrove.etcd_dist.Skel
