/- Distributed etcd crash safety, including authenticated workloads and revocable leases. -/
module
public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLawLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.BadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.BootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootMonoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.DiscoveryBadLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainArmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MainArmMaintLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdNetExts_hasReflect etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
  etcdFsSemOk

/-- The same crash boot rule applies to every deployment mode. Malformed deployments
stop during validation, before a member starts serving requests. -/
private theorem directSafe (hhost : netutil.GetDefaultHost.law) (hEM : Skel.distMainArm.law) (hEMm : distMainArmMaint.law) :
    etcd_robust.direct := by
  intro _ _ _ _ _ d Hdisc boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ servers d σs ++ (clients d σc ++ nodeMachines d σn) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := fun m hm =>
    machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1 (by simpa [machines, List.append_assoc] using hm)
  by_cases Hd : d.WellFormed
  · have hBoot : EtcdBootCAt (fun d' => d'.NoMaint ∧ d'.cfg.auth = d.cfg.auth ∧ lmOf d' = lmOf d) := by
      cases ha : d.cfg.auth
      · cases hm : lmOf d with
        | none => exact Skel.etcdBootCOff_retention Skel.distCorruptLinks_law_holds hhost hEM
        | mono => exact Skel.etcdBootCOff_mono Skel.distCorruptLinks_law_holds hhost hEM
        | revocable => exact Skel.etcdBootCOff_revocable Skel.distCorruptLinks_law_holds hhost hEM
      · apply Skel.etcdBootCMode_of_serve true (lmOf d) Skel.distCorruptLinks_law_holds hhost hEM
        intro _ _ _ _ _ _ _ _ _ G π L
        exact Serve_dist.specAtOn_live (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (lmOf d)
    refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      Hd.addrs.1 Hd.addrs.2 Hfs
      (fun _ hb => ?_)
    have hp : BootPremises d σs σc σn :=
      ⟨boot, Hdisc, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩
    by_cases hm : d.NoMaint
    · exact hBoot d Hd ⟨hm, rfl, rfl⟩ σs σc σn hp Hfips Hmux hb
    · exact etcdBootC_maint hhost hEMm d Hd hm σs σc σn hp Hfips Hmux hb
  · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      List.nodup_nil (by simp) Hfs (fun _ hb => ?_)
    obtain ⟨Hc, Hst⟩ := etcdBootCBad_holds hhost d Hd σs σc σn Hfips Hbinlog hb
    iintro -
    imodintro
    iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
      (fun _ => (iprop(True) : IProp etcdDistGF))
    isplitr
    · ipureintro
      exact Hc
    isplitr
    · ipureintro
      exact Hst
    isplitl
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
        iintro - %L %_ %_ - Hgs
        imodintro
        iexact Hgs))
      iempintro
    · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
      iempintro

/-- **`etcd_robust.direct` over both of a member's arms** (mainarm): `directSafe` with both arms' laws proved, from the one open law
`etcd_safe_of_hostLaw` takes, for the no-crash theorems of a deployment without a read proxy (kvremote's `etcd_kv_safe_nocrash`, through
`RobustWithAssumption.all_stable`). -/
theorem etcd_direct_of_hostLaw (hhost : netutil.GetDefaultHost.law) : etcd_robust.direct :=
  directSafe hhost Skel.Stage1.distMainArm_law_holds distMainArmMaint_law_holds

/-- Optional routing only changes the stable machines. Each selected
    client still serves its slot in the same checked KV history.

(mainarm, 2026-12-28; plan piece J) Over both of a member's arms (`server.MainDeploymentLogger`: `MainLogger` or etcd's own
`main`, at random): etcd's `main` is linked at every member without a health address (`Skel.Stage1.distMainArm_law_holds`,
`distMainArmMaint_law_holds`), and one law is open, `netutil.GetDefaultHost.law` (`embed`'s initializer, now run by the server's;
translated names-only). `etcd_safe` is this theorem at that law's proof. -/
theorem etcd_safe_noDiscovery_of_hostLaw (hhost : netutil.GetDefaultHost.law)
    [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hdisc : d.discovery = []) (boot : List LogEntry) (Hbf : BootFacts d boot) (Henv : EtcdEnv d)
    (σs σc σn : List state) (g : GlobalState) (plan : Option readlaunch.Plan) (Hplan : readlaunch.starts plan)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (readlaunch.programs d σc σn plan) g etcdThreads etcdSteps := by
  have hEM : Skel.distMainArm.law := Skel.Stage1.distMainArm_law_holds
  have hEMm : distMainArmMaint.law := distMainArmMaint_law_holds
  have hd := directSafe hhost hEM hEMm d Hdisc boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  cases plan with
  | none => exact hd
  | some r =>
    by_cases he : r.enabled d
    · rw [readlaunch.programs, ite_eq_left he]
      obtain ⟨ha, hok, hfresh, -, -⟩ := he
      obtain ⟨hstart, hbp⟩ := Hplan r rfl
      refine etcdNetExts_robust_stall ?_
      have hfs : ∀ m, m ∈ servers d σs ++ readlaunch.stable d r.addr r.count σc σn r.initial →
          Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
        intro m hm
        simp only [readlaunch.stable, List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | ((hm | hm) | hm)
        · exact machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1
            (List.mem_append_left _ (List.mem_append_left _ hm))
        · exact machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1
            (List.mem_append_left _ (List.mem_append_right _ hm))
        · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hm
          exact Hσn.2 _ (List.getElem_mem hi)
        · subst m; exact hstart
      by_cases Hd : d.WellFormed
      · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF)
          (r.addr :: d.addrs) (servers d σs) (readlaunch.stable d r.addr r.count σc σn r.initial)
          g etcdThreads etcdSteps 0 (Nat.zero_le _)
          (List.nodup_cons.mpr ⟨hfresh, Hd.addrs.1⟩) ?_ hfs (fun _ hb => ?_)
        · intro a ha'
          rcases List.mem_cons.mp ha' with rfl | h
          · exact hok
          · exact Hd.addrs.2 _ h
        exact bootWithReadProxy d Hd Hdisc ha r.addr r.count (addrOk_plainEndpoint hok)
          r.initial hbp σs σc σn ⟨boot, Hdisc, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ Hfips Hmux hhost hEMm hb
      refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF)
        [] (servers d σs) (readlaunch.stable d r.addr r.count σc σn r.initial)
        g etcdThreads etcdSteps 0 (Nat.zero_le _) List.nodup_nil (by simp) hfs (fun _ hb => ?_)
      obtain ⟨Hc, -⟩ := etcdBootCBad_holds hhost d Hd σs σc σn Hfips Hbinlog hb
      have Hst := readlaunch.stableBootBad d Hd r.addr r.count σc σn r.initial Hfips
        (fun σ h => Hbinlog σ (by rw [List.append_assoc]; exact List.mem_append_right _ h)) hbp
      iintro -
      imodintro
      iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
        (fun _ => (iprop(True) : IProp etcdDistGF))
      isplitr
      · ipureintro
        exact Hc
      isplitr
      · ipureintro
        exact Hst
      isplitl
      · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
          iintro - %L %_ %_ - Hgs
          imodintro
          iexact Hgs))
        iempintro
      · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
        iempintro
    rw [readlaunch.programs, ite_eq_right he]
    exact hd

/-- **A malformed deployment, with or without a discovery service**: every machine checks the deployment and returns. -/
theorem etcd_safe_malformed (hhost : netutil.GetDefaultHost.law)
    [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [launch_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.readlaunch.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment) (Hd : ¬ d.WellFormed) (σs σc σn : List state) (g : GlobalState) (σd : List state) (σz : state)
    (Hσd : σd.length = d.discovery.length ∧ ∀ p ∈ d.discovery.zip σd, ServerStart p.1 p.2) (Hσz : ClientStart σz)
    (plan : Option readlaunch.Plan) (Hplan : readlaunch.starts plan)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn ++ σd ++ [σz], (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.GodebugFips140Off) :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs ++ discoveryServers d σd) (readlaunch.programs d σc σn plan ++ discoverySize d σz) g etcdThreads etcdSteps := by
  refine etcdNetExts_robust_stall ?_
  have hbs : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" := fun σ h => Hbinlog σ (by simp [h])
  have hbc : ∀ σ ∈ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" := fun σ h =>
    Hbinlog σ (by rcases List.mem_append.mp h with h | h <;> simp [h])
  have hbd : ∀ σ ∈ σd, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"" := fun σ h => Hbinlog σ (by simp [h])
  have hbz := Hbinlog σz (by simp)
  -- the stable machines' start states
  have hstable : ∀ m ∈ readlaunch.programs d σc σn plan, Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
    have h0 : ∀ m ∈ clients d σc ++ nodeMachines d σn, Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
      intro m hm
      simp only [clients, nodeMachines, List.mem_append, List.mem_mapIdx] at hm
      rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact Hσc.2 _ (List.getElem_mem hi)
      · exact Hσn.2 _ (List.getElem_mem hi)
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
  have Hfs : ∀ m, m ∈ (servers d σs ++ discoveryServers d σd) ++ (readlaunch.programs d σc σn plan ++ discoverySize d σz) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := by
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
  refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
    (servers d σs ++ discoveryServers d σd) (readlaunch.programs d σc σn plan ++ discoverySize d σz) g etcdThreads etcdSteps 0
    (Nat.zero_le _) List.nodup_nil (by simp) Hfs (fun _ hb => ?_)
  have Hst : ∀ m ∈ readlaunch.programs d σc σn plan,
      Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (iprop(True) : IProp etcdDistGF) := by
    have h0 : ∀ m ∈ clients d σc ++ nodeMachines d σn,
        Net.DistBootWpSLT etcdThreads 0 etcdSteps m.1 m.2 (iprop(True) : IProp etcdDistGF) := by
      intro m hm
      simp only [clients, nodeMachines, List.mem_append, List.mem_mapIdx] at hm
      rcases hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact clientBootBad d Hd Hfips i _ (hbc _ (List.mem_append_left _ (List.getElem_mem hi)))
      · exact nodeBootBad d Hd Hfips i _ (hbc _ (List.mem_append_right _ (List.getElem_mem hi)))
    intro m hm
    cases plan with
    | none => exact h0 m hm
    | some r =>
      by_cases he : r.enabled d
      · rw [readlaunch.programs, ite_eq_left he] at hm
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hm
        exact readlaunch.stableBootBad d Hd r.addr r.count σc σn r.initial Hfips hbc (Hplan r rfl).2 j m hj
      · rw [readlaunch.programs, ite_eq_right he] at hm; exact h0 m hm
  iintro -
  imodintro
  iexists (fun _ (L : GooseLocalGS etcdDistGF) => ownGoState (hG := L.goose_go_stateGS) ∅),
    (fun _ => (iprop(True) : IProp etcdDistGF))
  isplitr
  · ipureintro
    intro i m hm
    have hm' := List.mem_of_getElem? hm
    simp only [servers, discoveryServers, List.mem_append, List.mem_mapIdx] at hm'
    rcases hm' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact crashBootBad_of_wp _ _ (fun L hL hE =>
        serverBadWp d Hd Hfips i L hL ((congrFun hE _).trans (hbs _ (List.getElem_mem hi))) hhost)
    · exact crashBootBad_of_wp _ _ (fun L hL hE =>
        discoveryBadWp d Hd Hfips i L hL ((congrFun hE _).trans (hbd _ (List.getElem_mem hi))) hhost)
  isplitr
  · ipureintro
    intro j m hm
    rcases List.mem_append.mp (List.mem_of_getElem? hm) with hm | hm
    · exact Hst m hm
    · unfold discoverySize at hm
      split at hm
      · exact absurd hm List.not_mem_nil
      · rw [List.mem_singleton.mp hm]; exact discoverySizeBootBad d Hd Hfips σz hbz
  isplitl
  · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => by
      iintro - %L %_ %_ - Hgs
      imodintro
      iexact Hgs))
    iempintro
  · iapply (BigSepL.bigSepL_intro (P := (iprop(emp) : IProp etcdDistGF)) (fun _ _ _ => BI.true_intro))
    iempintro

/-- **OPEN, not proved: a well-formed deployment with a discovery service.** `etcd_robust.spec` at `d.discovery ≠ []`: two clusters,
the discovery service's (`discoveryServers`, an ordinary cluster of `d.discoveryService`) and the members', which learn their configuration
from it (`v3discovery.JoinCluster`), and the machine that writes the cluster's size. What it needs, lemma by lemma: the branch's handoff. -/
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

/-- **The one `sorry` of the discovery work** (2026-12-28, branch `d4-disc-adapt/2026-12-28`, not landed): the two-cluster proof. While it
is here, `etcd_safe` and `etcd_safe_nocrash` are NOT proved. -/
theorem etcd_robust.discoveryCase_holds : etcd_robust.discoveryCase := by
  sorry

/-- **`etcd_robust.spec` from its cases**: no discovery service (the machine lists are the direct launch's), a malformed deployment (every
machine returns), and `etcd_robust.discoveryCase`. -/
theorem etcd_safe_of_hostLaw (hhost : netutil.GetDefaultHost.law) : etcd_robust.spec := by
  intro _ _ _ _ _ _ d boot Hbf dboot Hdbf Henv σs σc σn g σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  by_cases Hdisc : d.discovery = []
  · have hσd : σd = [] := by
      have := Hσd.1; rw [Hdisc] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst hσd
    have h := etcd_safe_noDiscovery_of_hostLaw hhost d Hdisc boot Hbf Henv σs σc σn g plan Hplan Hσs Hσc Hσn
      (fun σ h => HEnv σ (List.mem_append_left _ h))
      (fun σ h => Hbinlog σ (List.mem_append_left _ (List.mem_append_left _ h))) Hfips Hmux
    have h1 : discoveryServers d [] = [] := rfl
    have h2 : discoverySize d σz = [] := by unfold discoverySize; rw [ite_eq_left Hdisc]
    rw [h1, h2, List.append_nil, List.append_nil]
    exact h
  by_cases Hd : d.WellFormed
  · exact etcd_robust.discoveryCase_holds d Hd Hdisc boot Hbf dboot (Hdbf Hdisc) Henv σs σc σn g σd σz Hσd Hσz plan Hplan
      Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  · exact etcd_safe_malformed hhost d Hd σs σc σn g σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn Hbinlog Hfips

#print axioms etcd_safe_noDiscovery_of_hostLaw
#print axioms etcd_safe_of_hostLaw
#print axioms etcd_direct_of_hostLaw

/-- **`etcd_safe`, NOT proved while `etcd_robust.discoveryCase_holds` is a `sorry`** (mainarm, 2026-12-28): over both of a member's arms, `etcd_safe_of_hostLaw` at `netutil.GetDefaultHost.law_holds`. -/
theorem etcd_safe : etcd_robust.spec := etcd_safe_of_hostLaw netutil.GetDefaultHost.law_holds

#print axioms etcd_safe

end Perennial.EtcdGrove.etcd_dist
