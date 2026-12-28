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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.backup.WriterLinked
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
  intro _ _ _ _ _ d boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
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
      ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩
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
theorem etcd_safe_of_hostLaw (hhost : netutil.GetDefaultHost.law) : etcd_robust.spec := by
  have hEM : Skel.distMainArm.law := Skel.Stage1.distMainArm_law_holds
  have hEMm : distMainArmMaint.law := distMainArmMaint_law_holds
  intro _ _ _ _ _ _ d boot Hbf Henv σs σc σn g plan Hplan useBackup Hbackup Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  unfold stablePrograms
  split
  · rename_i h
    obtain ⟨pkg, new, write, sum, hconn, hread⟩ := Hbackup h.1 h.2
    obtain ⟨hm, ha, hw, Hd⟩ := h.2
    obtain ⟨m, hm⟩ := List.length_eq_one_iff.mp hm
    have hc : σc.length = 1 := by
      rw [Hσc.1, ← List.length_map (f := Workload.kind), hw]
      rfl
    obtain ⟨σ, rfl⟩ := List.length_eq_one_iff.mp hc
    rw [hm]
    exact etcd_robust_backup_putget hconn hread d Hd ha m hm boot Hbf Henv σ
      (Hσc.2 σ (by simp)) (Hbinlog σ (by simp)) σs g Hσs HEnv
      (fun σ' hs => Hbinlog σ' (by simp [hs])) Hfips Hmux hhost
  have hd := directSafe hhost hEM hEMm d boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  cases plan with
  | none => exact hd
  | some r =>
    by_cases he : r.enabled d
    · rw [readlaunch.programs, ite_eq_left he]
      obtain ⟨ha, hok, hfresh, -⟩ := he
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
        exact bootWithReadProxy d Hd ha r.addr r.count (addrOk_plainEndpoint hok)
          r.initial hbp σs σc σn ⟨boot, Hbf, Henv, Hσs, Hσc, Hσn, HEnv, Hbinlog⟩ Hfips Hmux hhost hEMm hb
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

#print axioms etcd_safe_of_hostLaw
#print axioms etcd_direct_of_hostLaw

/-- **`etcd_safe`** (mainarm, 2026-12-28): over both of a member's arms, `etcd_safe_of_hostLaw` at `netutil.GetDefaultHost.law_holds`. -/
theorem etcd_safe : etcd_robust.spec := etcd_safe_of_hostLaw netutil.GetDefaultHost.law_holds

#print axioms etcd_safe

end Perennial.EtcdGrove.etcd_dist
