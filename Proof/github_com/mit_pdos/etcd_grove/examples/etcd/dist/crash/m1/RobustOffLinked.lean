module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootMonoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
  etcdFsSemOk

/-- The service obligation for an auth-on boot at a fixed lease mode. -/
abbrev Serve_dist.CrashOn (lm : lease.Mode) : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [_root_.Perennial.errors.Assumptions] [_root_.Perennial.fmt.Assumptions]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.Assumptions] [go_etcd_io.etcd.cache.v3.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (L : GooseLocalGS etcdDistGF),
        Serve_dist.specAtMode (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) true lm

section
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [client_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
    (d : Deployment)
    (boot : List LogEntry) (Hbf : BootFacts d boot)
    (Henv : EtcdEnv d)
include boot Hbf Henv

/-- Robustness for every deployment, given a service proof only
when the deployment is well formed and uses auth. -/
theorem etcd_safe_modes_of_serve
    (Hexp : d.WellFormed → (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (hServe : d.WellFormed → d.cfg.auth = true → Serve_dist.CrashOn (lmOf d))
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ servers d σs ++ (clients d σc ++ nodeMachines d σn) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := fun m hm =>
    machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1 (by simpa [machines, List.append_assoc] using hm)
  by_cases Hd : d.WellFormed
  · have hBoot : EtcdBootCAt (fun d' => d'.cfg.auth = d.cfg.auth ∧ lmOf d' = lmOf d) := by
      cases ha : d.cfg.auth
      · cases hm : lmOf d with
        | none => exact Skel.etcdBootCOff_retention
        | mono => exact Skel.etcdBootCOff_mono
        | revocable => exact Skel.etcdBootCOff_revocable
      · exact Skel.etcdBootCMode_of_serve true (lmOf d) (hServe Hd ha)
    exact robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) d.addrs
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      Hd.addrs.1 Hd.addrs.2 Hfs
      (fun _ hb => hBoot d Hd ⟨rfl, rfl⟩ σs σc σn
        ⟨boot, Hbf, Henv, Hexp Hd, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ Hfips Hmux hb)
  · refine robust_of_dist_crash_adequacy_etcdNet idIssue_crash_interp (GF := etcdDistGF) []
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps 0 (Nat.zero_le _)
      List.nodup_nil (by simp) Hfs (fun _ hb => ?_)
    obtain ⟨Hc, Hst⟩ := etcdBootCBad_holds d Hd σs σc σn Hfips Hbinlog hb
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

/-- Robustness for every non-revocable deployment, given a service proof only
when the deployment is well formed and uses auth. -/
theorem etcd_safe_nonrevocable_of_serve
    (Hexp : d.WellFormed → (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (Hcls : d.WellFormed → lmOf d ≠ .revocable)
    (hServe : d.WellFormed → d.cfg.auth = true → Serve_dist.CrashOn (lmOf d))
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  exact etcd_safe_modes_of_serve d boot Hbf Henv Hexp hServe σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux

/-- All three lease modes when authentication is disabled. -/
theorem etcd_safe_off_modes
    (Hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (Hcls : d.WellFormed → d.cfg.auth = false)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  exact etcd_safe_modes_of_serve d boot Hbf Henv (fun _ => Hexp)
    (fun hd ha => by simp [Hcls hd] at ha) σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux

/-- The auth-off class includes both `.none` and `.mono`. -/
theorem etcd_safe_off_nonrevocable
    (Hexp : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry)
    (Hcls : d.WellFormed → d.cfg.auth = false ∧ lmOf d ≠ .revocable)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  exact etcd_safe_nonrevocable_of_serve d boot Hbf Henv (fun _ => Hexp) (fun hd => (Hcls hd).2)
    (fun hd ha => by simp [(Hcls hd).1] at ha) σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux

/-- Without leases the no-expiry premise follows from the workload class. -/
theorem etcd_safe_none_of_serve
    (Hcls : d.WellFormed → lmOf d = .none)
    (hServe : d.WellFormed → d.cfg.auth = true → Serve_dist.CrashOn .none)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  refine etcd_safe_nonrevocable_of_serve d boot Hbf Henv ?_ (fun hd => by rw [Hcls hd]; decide)
    (fun hd ha => by rw [Hcls hd]; exact hServe hd ha) σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  rintro Hd ⟨w, hw, h⟩
  simp only [Workload.needsNoExpiry, decide_eq_true_eq] at h
  have hlm := Hcls Hd
  unfold lmOf at hlm
  split at hlm
  · contradiction
  split at hlm
  · contradiction
  split at hlm
  · contradiction
  rcases h with h | h
  · exact absurd ((d.hasKind_iff (W64 6)).mpr ⟨w, hw, h⟩) (by assumption)
  · exact absurd ((d.hasKind_iff (W64 8)).mpr ⟨w, hw, h⟩) (by assumption)

/-- The conclusion of `etcd_robust.spec` for auth off and lease mode `.none`,
including automatic compaction. Malformed deployments need no class restriction.
No workload in the well-formed class needs a no-expiry assumption. -/
theorem etcd_safe_off_none
    (Hcls : d.WellFormed → d.cfg.auth = false ∧ lmOf d = .none)
    (σs σc σn : List state) (g : GlobalState)
    (Hσs : σs.length = d.members.length ∧ ∀ p ∈ d.members.zip σs, ServerStart p.1 p.2)
    (Hσc : σc.length = d.workloads.length ∧ ∀ σ ∈ σc, ClientStart σ)
    (Hσn : σn.length = d.nodeList.length ∧ ∀ σ ∈ σn, ClientStart σ)
    (HEnv : ∀ σ ∈ σs, (extLocal Fs.fsExt σ.world).env go!"ETCD_VERIFY" = go!"")
    (Hbinlog : ∀ σ ∈ σs ++ σc ++ σn, (extLocal Fs.fsExt σ.world).env go!"GRPC_BINARY_LOG_FILTER" = go!"")
    (Hfips : crypto.fips140.godebugFips140 = go!"" ∨
      crypto.fips140.godebugFips140 = go!"off")
    (Hmux : net.http.godebugHttpmuxgo121 ≠ go!"1") :
    @RobustWithAssumption _ etcdNetExtsReal _ lctx (@etcdEnvAssumption _ etcdNetExtsReal _ _)
      (servers d σs) (clients d σc ++ nodeMachines d σn) g etcdThreads etcdSteps := by
  exact etcd_safe_none_of_serve d boot Hbf Henv (fun hd => (Hcls hd).2)
    (fun hd ha => by simp [(Hcls hd).1] at ha) σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux

end

end Perennial.EtcdGrove.etcd_dist
