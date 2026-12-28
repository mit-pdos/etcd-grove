/- Register Snapshot on the same client address as the other Maintenance
methods. Each generation supplies its own backend and download slots. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotMemberLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

open CorruptionCheck go_etcd_io.etcd.server.v3.etcdserver.api

/-- The second startup arm receives the same election domain and per-heap
hash factory as the first. The digest is common to every generation. -/
abbrev distMainArmSnap.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode) (kf : w64 → Option GName) (digest : List w8 → List w8)
        (hashState : GooseLocalGS etcdDistGF → GoInterfaceOk → List w8 → IProp etcdDistGF),
        d.WellFormed → d.cfg.auth = false → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → leaseModeOk d lm →
        (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
        Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm → crypto.fips140.GodebugFips140Off →
        net.http.godebugHttpmuxgo121 ≠ go!"1" → backend.SnapshotPipe.eligible c.γ →
        (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
          backend.SnapshotPipe.hashFactory (hashState L) digest) →
        (∀ bs, (digest bs).length = 32) →
        Nonempty (Robust.EtcdMainArm (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π bl c i)) c d (d.withClientPlan input) bl i (kf (memberIdD d i))
          (withHealth d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))

/-- In an auth-off deployment with one voter, the election domain returned by
startup pins the serving backend. The explicit hash binding supplies the same
digest across generations and a constructor per local heap. This step
registers the service for the proof of Save, with no freshness
guarantee relative to the last write. -/
theorem clusterStartDCC_maint_snapshot [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    (id : w64) (hid : d.ids = [id])
    {lm : lease.Mode} (hlx : leaseModeOk d lm) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    (kf : w64 → Option GName)
    (digest : List w8 → List w8)
    (hashState : GooseLocalGS etcdDistGF → GoInterfaceOk → List w8 → IProp etcdDistGF)
    (hNew : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      backend.SnapshotPipe.hashFactory (hashState L) digest)
    (hdigest : ∀ bs, (digest bs).length = 32)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : distMainArmSnap.law) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : ClusterNames) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, withHealth d kf
          (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c n.client n.id) ∗
        ([∗list] id ∈ d.ids, lease.lessorSlot (GF := etcdDistGF) (c.ls id)) ∗
        ⌜∀ (i : Nat) (m : Member) (env : GoString → GoString), d.members[i]? = some m →
          env go!"ETCD_VERIFY" = go!"" → env go!"GRPC_BINARY_LOG_FILTER" = go!"" →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            (serverProg (d.withClientPlan input) i) env (Pc i)⌝ ∗
        (authExpiryCap d.cfg.auth c.γk -∗ [∗list] i ↦ m ∈ d.members, ∀ (L : GooseLocalGS etcdDistGF) (σ : state),
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          ⌜ServerStart m σ⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L)) := by
  have hcs := clusterStartDCC_R_lx_at_input (wt := false) input d Hd hlx boot Hbf Henv Hfips Hmux Hrb
    (fun c i => Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π boot c i))
    kf (withHealth d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest))
    (snapshot_addrsSet d Hd.idsNodup.1 kf digest)
    (withHealth_member d Hd.idsNodup.1 kf _) (fun c => some (Skel.X04.backupAt c))
    (fun c i hcret hprefix hs => Skel.Stage1.liveLaws c d boot i _ Hd hcret Hrb Henv hlx hprefix hs Hfips hCL
      (server.needPub lm (kf (memberIdD d i))) true (d.mayStopAt i))
    (fun _ _ => rfl)
    (fun c i m hm hs hids L => by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      rw [ha]
      intro th rb
      revert th rb
      refine Serve_dist.specAtMember_mono (hG := ⟨G, atCtx L⟩) (withHealth_addr d kf _ c _ _) ?_
      intro th rb
      exact Serve_dist.specAtMember_snapshot (hG := ⟨G, atCtx L⟩) kf c lm m.client (memberIdD d i)
        hs.1.2.2.2.2.2.1 (snapshotEligible_of_start d Hd c.γ id hids hid)
        digest (hashState L) (hNew L) hdigest) hCL hhost
    (fun c i hcret hprefix hs hids => Classical.choice
      (hEM input d boot c i lm kf digest hashState Hd ha hcret Hrb Henv hlx hprefix hs Hfips Hmux
        (snapshotEligible_of_start d Hd c.γ id hids hid) hNew hdigest))
  iintro #Hreg Hkvf Hs
  imod hcs $$ Hreg Hkvf Hs with ⟨%c, %Hc, #Hcf, Hetcd, Hdar, #Hcs, #Hsl, %Hwp, Hfirst⟩
  imodintro
  iexists c, (fun i => Robust.memberPcViewAt (GF := etcdDistGF)
    (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π boot c i)) c d boot i (kf (memberIdD d i))
    (withHealth d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c
      (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))
  isplitr
  · ipureintro; exact Hc
  iframe Hcf Hetcd Hdar Hcs Hsl
  isplitr
  · ipureintro; exact Hwp
  iexact Hfirst

end Perennial.EtcdGrove.etcd_dist
end
