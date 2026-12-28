/- A single registration per member, shared by all generations and all
clients. Both kinds of startup publish the server used by Maintenance. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmGetProp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintDefragCalleeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintServeMemberLinked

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

/-- **The second arm of a member of a deployment with Maintenance clients** (mainarm, 2026-12-28): `Skel.distMainArm.law` at the address
`clusterStartDCC_maint` gives its members (the Maintenance floors, the health address), at the member's KV floor. Proved:
`distMainArmMaint_law_holds` (`MainArmMaintLinked.lean`, by `Stage1.etcdMainArm_of`). -/
abbrev distMainArmMaint.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode) (kf : w64 → Option GName), d.WellFormed → d.cfg.auth = false → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d →
        leaseModeOk d lm → (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
        Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm → crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
        Nonempty (Robust.EtcdMainArm (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π bl c i)) c d (d.withClientPlan input) bl i (kf (memberIdD d i))
          (withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))

/-- **Both arms of every member of a deployment `d` with Maintenance clients** (`Robust.MemberArms`): `distMainArmMaint.law` and, if `d` has a
discovery service, the two calls at the configuration that names it. -/
abbrev distMemberArmsMaint.law (d : Deployment) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode) (kf : w64 → Option GName), d.WellFormed → d.cfg.auth = false → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d →
        leaseModeOk d lm → (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) →
        Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm → crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
        Nonempty (Robust.MemberArms (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π bl c i)) c d (d.withClientPlan input) bl i (kf (memberIdD d i))
          (withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))

theorem distMemberArmsMaint.ofDirect {d : Deployment} (h : d.discovery = []) (hEM : distMainArmMaint.law) : distMemberArmsMaint.law d := by
  intro _ _ _ _ G π input bl c i lm kf Hd ha hcret hb Henv hlx hprefix hs Hfips Hmux
  exact (hEM input d bl c i lm kf Hd ha hcret hb Henv hlx hprefix hs Hfips Hmux).map (Robust.MemberArms.ofDirect h)

/-- Compose the actual disk laws with the Maintenance registration.
The running server supplies the defrag call. The GET proposal and
application result ensure the alarm list is empty. -/
theorem clusterStartDCC_maint [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    (input d : Deployment) (Hd : d.WellFormed) (ha : d.cfg.auth = false)
    {lm : lease.Mode} (hlx : leaseModeOk d lm) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps)
    -- (#102 item 9) each member's KV floor, `noFloor` for none
    (kf : w64 → Option GName)
    -- (#99 boot9) the #99 premises, bundled: on the #99 branches until `corruptLinks_law_holds` (the landing gate)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    -- (mainarm) `embed`'s initializer, now part of the server's, and every member's second arm
    (hhost : netutil.GetDefaultHost.law) (hEM : distMemberArmsMaint.law d) :
    letI := etcdNetExtsCrashInterpD4b; (⊢ discAt d -∗ regCtx -∗ ([∗list] i ↦ _m ∈ d.members, kvFloorFresh (GF := etcdDistGF) (kf (memberIdD d i))) -∗ ([∗list] a ∈ d.members.flatMap Member.addrs, addrUnset a) ={⊤}=∗
      ∃ (c : ClusterNames) (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF),
        ⌜c.γk.log0 = [[], []] ∧ c.γk.lm = lm ∧ c.γk.cret = cretOf d ∧ c.NamesInj⌝ ∗
        clusterFactsOf (GF := etcdDistGF) c d.cfg.auth ∗
        (if d.cfg.auth then
          iprop(⌜c.γk.rlog = c.γ.log⌝ ∗
            etcdKV c.γk (kvStateOf (kvModel c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
            authHistView c.γk [srvAuthSt0])
        else etcdKV c.γk (kvModelSt c.γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
        disarmPend c.γk ∗
        ([∗list] n ∈ cmsD d, withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c n.client n.id) ∗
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
    kf (withHealth d kf (maintAddrAt (GF := etcdDistGF) kf))
    (addrsSet_withHealth d Hd.idsNodup.1 kf _ (maintClientsAt_start kf)) (withHealth_member d Hd.idsNodup.1 kf _)
    (fun _ => some server.liveDfAt)
    (fun c i hcret hprefix hs => Skel.Stage1.liveLaws c d boot i _ Hd hcret Hrb Henv hlx hprefix hs Hfips hCL
      (server.needPub lm (kf (memberIdD d i))) (stop := d.mayStopAt i))
    (fun _ _ => rfl)
    (fun c i m hm hs _ L => by
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      rw [ha]
      intro th rb
      revert th rb
      refine Serve_dist.specAtMember_mono (hG := ⟨G, atCtx L⟩) (withHealth_addr d kf _ c _ _) ?_
      intro th rb
      exact Serve_dist.specAtMember_maint (hG := ⟨G, atCtx L⟩) kf c lm m.client (memberIdD d i)
        hs.1.2.2.2.2.2.1 server.srvLiveDf
        (fun {_ _} s E => maintDefrag_callee EtcdServer.wp_Defragment s E)) hCL hhost
    (fun c i hcret hprefix hs => Classical.choice (hEM input boot c i lm kf Hd ha hcret Hrb Henv hlx hprefix hs Hfips Hmux))
  iintro #Hdsc #Hreg Hkvf Hs
  imod hcs $$ Hdsc Hreg Hkvf Hs with ⟨%c, %Hc, #Hcf, Hetcd, Hdar, #Hcs, #Hsl, %Hwp, Hfirst⟩
  imodintro
  iexists c, (fun i => Robust.memberPcViewAt (GF := etcdDistGF)
    (Skel.ImgR.IB (Skel.Stage1.realRGuarded (G := G) d π boot c i)) c d boot i (kf (memberIdD d i))
    (withHealth d kf (maintAddrAt kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).client (d.ids.getD i (W64 0))))
  isplitr
  · ipureintro; exact Hc
  iframe Hcf Hetcd Hdar Hcs Hsl
  isplitr
  · ipureintro; exact Hwp
  iexact Hfirst

end Perennial.EtcdGrove.etcd_dist
end
