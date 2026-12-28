/-
**A deployment with a discovery service: the two clusters started in one adequacy call** (discovery, 2026-12-28). The discovery service's
cluster is an ordinary one (`clusterStartDCC_none_prog` at `d.discoveryService`, its members running `discoveryProg`), its KV's invariant
says that only the deployment's table is written there (`discTable_start`), and the machine that writes the cluster's size boots from
it (`discoverySizeBoot`). What is left is a named hypothesis, `discMemberArms.law`: a member's
`MainLogger` and `EtcdMain` at the configuration that names the service (`Robust.DiscoveryCalls`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.DiscoveryBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClusterStartNoneLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainArmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootMonoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.BootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainDiscoveryRun
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ReadLaunch

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

theorem EtcdEnv.discoveryService {d : Deployment} (h : EtcdEnv d) : EtcdEnv d.discoveryService :=
  ⟨h.repliesFit, h.disk, h.leasePeers, h.peerRequests⟩

/-- The address of the read proxy's machine, if it runs. -/
def planAddrs (d : Deployment) (plan : Option readlaunch.Plan) : List GoString :=
  open Classical in match plan with
  | none => []
  | some r => if r.enabled d then [r.addr] else []

theorem planAddrs_mem {d : Deployment} {plan : Option readlaunch.Plan} {a : GoString} (h : a ∈ planAddrs d plan) :
    Net.addrOk a = true ∧ a ∉ d.addrs ∧ a ∉ d.discovery.flatMap Member.addrs := by
  unfold planAddrs at h
  cases plan with
  | none => simp at h
  | some r =>
    simp only at h
    split at h
    · rename_i he
      rw [List.mem_singleton.1 h]
      exact ⟨he.2.1, he.2.2.1, he.2.2.2.1⟩
    · simp at h

theorem planAddrs_nodup (d : Deployment) (plan : Option readlaunch.Plan) : (planAddrs d plan).Nodup := by
  unfold planAddrs
  cases plan with
  | none => simp
  | some r => simp only; split <;> simp

/-- **OPEN: a member of a deployment with a discovery service.** Both arms of its program (`Robust.MemberArms`), at each class of deployment:
without Maintenance clients (`Skel.distMemberArms.law`) and with them (`distMemberArmsMaint.law`). etcd's own main's arm is proved at every
deployment (`Skel.distMainArm.law`, `distMainArmMaint.law`), so what is open is `Robust.DiscoveryCalls`: `MainLogger` and `EtcdMain` at the
configuration that names the service, from what the member's run holds anyway and `discStart d`. -/
def discMemberArms.law : Prop :=
  ∀ d : Deployment, d.discovery ≠ [] → Skel.distMemberArms.law d ∧ (d.cfg.auth = false → distMemberArmsMaint.law d)

/-- **The members of a deployment, and their clients, boot from the service's start**: the crash boot update of `d`'s own machines, with the
read proxy's machine, given the network's registry and `discAt d`. Proved from both arms of `d`'s members (`bootMembers_of`). -/
def bootMembers.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (_hEM : Skel.distMemberArms.law d) (_hEMm : d.cfg.auth = false → distMemberArmsMaint.law d)
    (boot : List LogEntry) (_Hbf : BootFacts d boot) (_Henv : EtcdEnv d)
    (σs σc σn : List state) (plan : Option readlaunch.Plan) (_Hplan : readlaunch.starts plan)
    (_Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (_Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (_Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (_HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (_Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    letI := etcdNetExtsCrashInterpD4b
    ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS], receiptBound etcdDistGF ≤ etcdSteps →
      ⊢ regCtx -∗ discAt d -∗ ([∗list] a ∈ planAddrs d plan ++ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (readlaunch.programs d σc σn plan)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ readlaunch.programs d σc σn plan, Ps j

theorem bootMembers_of (hhost : netutil.GetDefaultHost.law) : bootMembers.law := by
  intro _ _ _ _ _ _ d Hd hEM hEMm boot Hbf Henv σs σc σn plan Hplan Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux G π hb
  have hp : BootPremisesAt d σs σc σn := ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩
  have direct : ⊢ regCtx -∗ discAt d -∗ ([∗list] a ∈ d.addrs, Net.addrUnset a) ={⊤}=∗
        ∃ (Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF) (Ps : Nat → IProp etcdDistGF),
          ⌜∀ (i : Nat) (m : Expr × state), (servers d σs)[i]? = some m →
            Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
              m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
          ⌜∀ (j : Nat) (m : Expr × state), (clients d σc ++ nodeMachines d σn)[j]? = some m →
            Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (Ps j)⌝ ∗
          ([∗list] i ↦ m ∈ servers d σs, ∀ L : GooseLocalGS etcdDistGF,
            ⌜L.goose_go_local_context = lctx⌝ -∗
            ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
            Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
            ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) ∗
          [∗list] j ↦ _m ∈ clients d σc ++ nodeMachines d σn, Ps j := by
    by_cases hm : d.NoMaint
    · cases ha : d.cfg.auth
      · cases hl : lmOf d with
        | none => exact Skel.etcdBootCOff_retention Skel.distCorruptLinks_law_holds hhost d Hd ⟨hm, ha, hl, hEM⟩ σs σc σn hp Hfips Hmux hb
        | mono => exact Skel.etcdBootCOff_mono Skel.distCorruptLinks_law_holds hhost d Hd ⟨hm, ha, hl, hEM⟩ σs σc σn hp Hfips Hmux hb
        | revocable => exact Skel.etcdBootCOff_revocable Skel.distCorruptLinks_law_holds hhost d Hd ⟨hm, ha, hl, hEM⟩ σs σc σn hp Hfips Hmux hb
      · refine Skel.etcdBootCMode_of_serve true (lmOf d) Skel.distCorruptLinks_law_holds hhost ?_ d Hd ⟨hm, ha, rfl, hEM⟩ σs σc σn hp Hfips Hmux hb
        intro _ _ _ _ _ _ _ _ _ G π L
        exact Serve_dist.specAtOn_live (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (lmOf d)
    · exact etcdBootC_maint hhost d Hd ⟨hm, hEMm (Deployment.authOff_of_maint Hd hm)⟩ σs σc σn hp Hfips Hmux hb
  cases plan with
  | none => exact direct
  | some r =>
    by_cases he : r.enabled d
    · simp only [readlaunch.programs, planAddrs, ite_eq_left he, List.singleton_append]
      obtain ⟨ha, hok, hfresh, -, -⟩ := he
      obtain ⟨hstart, hbp⟩ := Hplan r rfl
      exact bootWithReadProxy d Hd ha r.addr r.count (addrOk_plainEndpoint hok) r.initial hbp σs σc σn hp Hfips Hmux hhost (hEMm ha) hb
    · simp only [readlaunch.programs, planAddrs, ite_eq_right he, List.nil_append]
      exact direct

/-- **`etcd_robust.spec`'s case of a well-formed deployment with a discovery service.** Two clusters, the discovery service's
(`discoveryServers`, an ordinary cluster of `d.discoveryService`) and the members', which learn their configuration from it
(`v3discovery.JoinCluster`), and the machine that writes the cluster's size. -/
def etcd_robust.discoveryCase : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (_Hd : d.WellFormed) (_Hdisc : d.discovery ≠ [])
    (boot : List LogEntry) (_Hbf : BootFacts d boot)
    (dboot : List LogEntry) (_Hdbf : BootFacts d.discoveryService dboot) (_Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState) (σd : List state) (σz : state)
    (_Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2) (_Hσz : ClientStart σz)
    (plan : Option readlaunch.Plan) (_Hplan : readlaunch.starts plan)
    (_Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (_Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (_Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (_HEnv : ∀ σ ∈ σs ++ σd, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (_Hbinlog : ∀ σ ∈ σs ++ σc ++ σn ++ σd ++ [σz], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (_Hfips : crypto.fips140.GodebugFips140Off) (_Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1"),
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs ++ discoveryServers d σd) (readlaunch.programs d σc σn plan ++ discoverySize d σz) g etcdThreads etcdSteps

omit [ExtSemantics clockExt] [ClockSemOk] in
/-- A separating list over one list from one over another of the same length. -/
theorem bigSepL_reindex {GF : BundledGFunctors} {A B : Type _} : ∀ (l : List A) (l' : List B) (_ : l.length = l'.length)
    (Φ : Nat → A → IProp GF) (Ψ : Nat → B → IProp GF) (_ : ∀ i a b, l[i]? = some a → l'[i]? = some b → Φ i a ⊢ Ψ i b),
    ([∗list] i ↦ a ∈ l, Φ i a) ⊢ [∗list] i ↦ b ∈ l', Ψ i b
  | [], [], _, _, _, _ => by
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | a :: l, b :: l', hl, Φ, Ψ, h => by
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Ha, H⟩
    iapply BigSepL.bigSepL_cons.2
    isplitl [Ha]
    · iapply (h 0 a b rfl rfl) $$ Ha
    · iapply (bigSepL_reindex l l' (by simpa using hl) (fun i => Φ (i + 1)) (fun i => Ψ (i + 1)) (fun i a b h1 h2 => h (i + 1) a b h1 h2)) $$ H

omit [ClockSemOk] in
/-- Every machine starts with a well-formed file system. -/
theorem twoCluster_fsInit [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] (d : Deployment)
    (σs σc σn : List state) (σd : List state) (σz : state)
    (Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2) (Hσz : ClientStart σz)
    (plan : Option readlaunch.Plan) (Hplan : readlaunch.starts plan)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ) :
    ∀ m, m ∈ (servers d σs ++ discoveryServers d σd) ++ (readlaunch.programs d σc σn plan ++ discoverySize d σz) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
  have h0 : ∀ m ∈ clients d σc ++ nodeMachines d σn, Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    intro m hm
    simp only [clients, nodeMachines, List.mem_append, List.mem_mapIdx] at hm
    rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Hσc.2 _ (List.getElem_mem hi)
    · exact Hσn.2 _ (List.getElem_mem hi)
  have hstable : ∀ m ∈ readlaunch.programs d σc σn plan, Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    intro m hm
    cases plan with
    | none => exact h0 m hm
    | some r =>
      by_cases he : r.enabled d
      · rw [readlaunch.programs, ite_eq_left he] at hm
        simp only [readlaunch.stable, clients, List.mem_append, List.mem_mapIdx, List.mem_singleton] at hm
        rcases hm with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl
        · exact Hσc.2 _ (List.getElem_mem hi)
        · exact Hσn.2 _ (List.getElem_mem hi)
        · exact (Hplan r rfl).1
      · rw [readlaunch.programs, ite_eq_right he] at hm; exact h0 m hm
  have hzip : ∀ {ms : List Member} {σs : List state}, σs.length = ms.length → (∀ p ∈ ms.zip σs, ServerStart p.1 p.2) →
      ∀ σ ∈ σs, Fs.FsInit (extLocal Fs.fsExt σ.world) := by
    intro ms σs hl h σ hσ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hσ
    have hi' : i < ms.length := hl ▸ hi
    exact (h (ms[i], σs[i]) (List.mem_iff_getElem.mpr
      ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩)).1
  intro m hm
  rcases List.mem_append.mp hm with hm | hm
  · simp only [servers, discoveryServers, List.mem_append, List.mem_mapIdx] at hm
    rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hzip Hσs.1 Hσs.2 _ (List.getElem_mem hi)
    · exact hzip Hσd.1 Hσd.2 _ (List.getElem_mem hi)
  · rcases List.mem_append.mp hm with hm | hm
    · exact hstable m hm
    · unfold discoverySize at hm
      split at hm
      · exact absurd hm List.not_mem_nil
      · rw [List.mem_singleton.mp hm]; exact Hσz

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
/-- **The discovery service's cluster started**: what the machines that use it take (`discStart`), and each of its members' crash boot. -/
theorem discClusterStart (hhost : netutil.GetDefaultHost.law) (d : Deployment) (Hd : d.WellFormed) (Hdisc : d.discovery ≠ [])
    (dboot : List LogEntry) (Hdbf : BootFacts d.discoveryService dboot) (Henv : EtcdEnv d) (σd : List state)
    (Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2)
    (HEnv : ∀ σ ∈ σd, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σd, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1")
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (Hrb : receiptBound etcdDistGF ≤ etcdSteps) :
    letI := etcdNetExtsCrashInterpD4b
    (⊢ regCtx -∗ ([∗list] a ∈ d.discovery.flatMap Member.addrs, Net.addrUnset a) ={⊤}=∗
      ∃ Pc : Nat → GooseLocalGS etcdDistGF → IProp etcdDistGF, discStart d ∗
        ⌜∀ (i : Nat) (m : Expr × state), (discoveryServers d σd)[i]? = some m →
          Net.CrashBootWpGT etcdCQ (etcdIdCrashRest idIssue_crash_interp) etcdThreads 0 etcdSteps
            m.1 (extLocal Fs.fsExt m.2.world).env (Pc i)⌝ ∗
        [∗list] i ↦ m ∈ discoveryServers d σd, ∀ L : GooseLocalGS etcdDistGF,
          ⌜L.goose_go_local_context = lctx⌝ -∗
          ⌜@ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads⌝ -∗
          Net.fsStartResG L (extLocal Fs.fsExt m.2.world) -∗
          ownGoState (hG := L.goose_go_stateGS) ∅ ={⊤}=∗ Pc i L) := by
  have hmem : ∀ {i : Nat} {m : Expr × state}, (discoveryServers d σd)[i]? = some m →
      ∃ (mm : Member) (σ : state), d.discovery[i]? = some mm ∧ σ ∈ σd ∧ ServerStart mm σ ∧ m = (discoveryProg d i, σ) := by
    intro i m h
    unfold discoveryServers at h
    rw [List.getElem?_mapIdx] at h
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hi, hσ'⟩ := List.getElem?_eq_some_iff.1 hσ
    have hi' : i < d.discovery.length := Hσd.1 ▸ hi
    refine ⟨d.discovery[i], σ, List.getElem?_eq_getElem hi', hσ' ▸ List.getElem_mem hi, ?_, rfl⟩
    exact Hσd.2 (d.discovery[i], σ) (List.mem_iff_getElem.2 ⟨i, by rw [List.length_zip]; omega, by rw [List.getElem_zip, hσ']⟩)
  have hst := clusterStartDCC_none_prog d.discoveryService (Hd.discoveryService Hdisc) rfl dboot Hdbf Henv.discoveryService Hfips Hmux Hrb
    (fun L => Skel.distCorruptLinks_law_holds L) hhost Skel.Stage1.distMainArm_law_holds (discoveryProg d) (memberProgOk_discovery Hfips d)
  iintro #Hreg Hs
  imod hst $$ Hreg Hs with ⟨%c, %Pc, %Hc, #Hcf, Hetcd, #Hcs, -, %Hwp, Hfirst⟩
  isimp only [show d.discoveryService.cfg.auth = false from rfl, Bool.false_eq_true, ↓reduceIte] at Hetcd
  isimp only [show d.discoveryService.cfg.auth = false from rfl] at Hcf
  isimp only [show d.discoveryService.cfg.auth = false from rfl] at Hcs
  ihave #Hkv : kvInv (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk $$ []
  · iunfold clusterFactsOf at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨-, -, -, -, -, #Hkv, -⟩
    iExactEq Hkv; rfl
  imod (discTable_start d dboot Hdbf (default : GooseLocalGS etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk Hc.1 (disc.table d)) $$ Hkv Hetcd with #Ht
  ihave #Hm : membersAt (Gg := G) (d.discovery.map Member.client) (c.view false) $$ []
  · iunfold membersAt
    ihave Hcs' := clientSvc_members d.discoveryService (c.view false) $$ Hcs
    rw [BigSepL.bigSepL_map]
    iapply (BigSepL.bigSepL_mono (fun {_ m} _ => ?_)) $$ Hcs'
    iintro Ha
    iexists (memberId (go!"http://" ++ m.peer) d.discoveryService.token)
    iapply callerAddrAt_of_addr $$ Ha
  imodintro
  iexists Pc
  isplitr
  · iunfold discStart
    iexists (c.view false)
    isplitr
    · ipureintro; rfl
    iframe Hm
    iexact Ht
  isplitr
  · ipureintro
    intro i m h
    obtain ⟨mm, σ, hmm, hσ, -, rfl⟩ := hmem h
    exact Hwp i mm _ hmm (HEnv σ hσ) (Hbinlog σ hσ)
  -- each member's first start, from its machine's
  iapply (bigSepL_reindex d.discovery (discoveryServers d σd) (by simp [discoveryServers, Hσd.1]) _ _ (fun i mm m h1 h2 => ?_)) $$ Hfirst
  obtain ⟨mm', σ, hmm, -, hS, rfl⟩ := hmem h2
  have e : mm = mm' := Option.some.inj (h1.symm.trans hmm)
  subst e
  iintro H %L %hL %hT Hfs Hgs
  iapply H $$ %L %σ %hL %hT %hS Hfs Hgs

/-- The two clusters' addresses, and the proxy's, are distinct and valid. -/
theorem twoCluster_addrs {d : Deployment} (Hd : d.WellFormed) (Hdisc : d.discovery ≠ []) (plan : Option readlaunch.Plan) :
    ((planAddrs d plan ++ d.addrs) ++ d.discovery.flatMap Member.addrs).Nodup ∧
      ∀ a ∈ (planAddrs d plan ++ d.addrs) ++ d.discovery.flatMap Member.addrs, Net.addrOk a = true := by
  have hds := Hd.discoveryService Hdisc
  have he : d.discoveryService.addrs = d.discovery.flatMap Member.addrs := List.append_nil _
  have h1 := hds.addrs
  rw [he] at h1
  constructor
  · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨planAddrs_nodup d plan, Hd.addrs.1, ?_⟩, h1.1, ?_⟩
    · rintro a ha b hb rfl; exact (planAddrs_mem ha).2.1 hb
    · rintro a ha b hb rfl
      rcases List.mem_append.1 ha with ha | ha
      · exact (planAddrs_mem ha).2.2 hb
      · exact (Hd.2 Hdisc).2.2 a hb ha
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact (planAddrs_mem ha).1
      · exact Hd.addrs.2 a ha
    · exact h1.2 a ha

end etcd_dist

namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

set_option maxHeartbeats 1600000 in
/-- **The two clusters in one adequacy call**: `etcd_robust`'s discovery case from both arms of the members' programs. -/
theorem etcd_robust.discoveryCase_of (hhost : netutil.GetDefaultHost.law) (hM : discMemberArms.law) : etcd_robust.discoveryCase := by
  intro _ _ _ _ _ _ d Hd Hdisc boot Hbf dboot Hdbf Henv σs σc σn g σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  refine etcdNetExts_robust_stall ?_
  have hA := twoCluster_addrs Hd Hdisc plan
  refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF)
    ((planAddrs d plan ++ d.addrs) ++ d.discovery.flatMap Member.addrs)
    (servers d σs ++ discoveryServers d σd) (readlaunch.programs d σc σn plan ++ discoverySize d σz) g etcdThreads etcdSteps 0
    (Nat.zero_le _) hA.1 hA.2 (twoCluster_fsInit d σs σc σn σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn) (fun _ hb => ?_)
  have hz : discoverySize d σz = [(discoverySizeProg d, σz)] := by unfold discoverySize; rw [ite_eq_right Hdisc]
  rw [hz]
  iintro Hs
  icases BigSepL.bigSepL_append.1 $$ Hs with ⟨Hs, Hds⟩
  imod netProto_alloc ⊤ with ⟨%π, #Hreg⟩
  imod (discClusterStart hhost d Hd Hdisc dboot Hdbf Henv σd Hσd (fun σ h => HEnv σ (List.mem_append_right _ h))
    (fun σ h => Hbinlog σ (List.mem_append_left _ (List.mem_append_right _ h))) Hfips Hmux hb) $$ Hreg Hds
    with ⟨%Pd, #Hstart, %Hwd, Hfd⟩
  obtain ⟨hEM, hEMm⟩ := hM d Hdisc
  imod (bootMembers_of hhost d Hd hEM hEMm boot Hbf Henv σs σc σn plan Hplan Hσs Hσc Hσn (fun σ h => HEnv σ (List.mem_append_left _ h))
    (fun σ h => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ h))) Hfips Hmux hb) $$ Hreg [] Hs
    with ⟨%Pm, %Ps, %Hwm, %Hws, Hfm, Hst⟩
  · iapply discAt_start; iexact Hstart
  imodintro
  iexists (fun i L => if i < (servers d σs).length then Pm i L else Pd (i - (servers d σs).length) L),
    (fun j => if j < (readlaunch.programs d σc σn plan).length then Ps j else discSizeStart d)
  isplitr
  · ipureintro
    intro i m hm
    by_cases hi : i < (servers d σs).length
    · rw [List.getElem?_append_left hi] at hm
      simp only [hi, if_true]
      exact Hwm i m hm
    · rw [List.getElem?_append_right (by omega)] at hm
      simp only [hi, if_false]
      exact Hwd _ m hm
  isplitr
  · ipureintro
    intro j m hm
    by_cases hj : j < (readlaunch.programs d σc σn plan).length
    · rw [List.getElem?_append_left hj] at hm
      simp only [hj, if_true]
      exact Hws j m hm
    · rw [List.getElem?_append_right (by omega)] at hm
      simp only [hj, if_false]
      rw [List.mem_singleton.1 (List.mem_of_getElem? hm)]
      exact discoverySizeBoot d Hd Hdisc Hfips σz (Hbinlog _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  isplitl [Hfm Hfd]
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hfm]
    · iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfm
      have hi := (List.getElem?_eq_some_iff.1 hm).1
      simp only [hi, if_true]
      exact .rfl
    · iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hfd
      have hi : ¬ i + (servers d σs).length < (servers d σs).length := by omega
      simp only [hi, if_false, Nat.add_sub_cancel]
      exact .rfl
  · iapply BigSepL.bigSepL_append.2
    isplitl [Hst]
    · iapply (BigSepL.bigSepL_mono (fun {i m} hm => ?_)) $$ Hst
      have hi := (List.getElem?_eq_some_iff.1 hm).1
      simp only [hi, if_true]
      exact .rfl
    · iapply BigSepL.bigSepL_singleton.2
      simp only [Nat.zero_add, Nat.lt_irrefl, if_false]
      iunfold discSizeStart
      iexists π
      iexact Hstart

end etcd_dist
end EtcdGrove
end Perennial

end
