/- Distributed etcd crash safety, including authenticated workloads and revocable leases. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.AuthServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootMonoLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootBad
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProgramLogic Robustness go_etcd_io.raft.v3 Net

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasFs etcdNetExts_hasNet etcdNetExts_hasReflect etcdFsSemStall GooseGlobalGS.gooseInvGS etcdNetExts_hasClock
  etcdFsSemOk

/-- The same crash boot rule applies to every deployment mode. Malformed deployments
stop during validation, before a member starts serving requests. -/
theorem etcd_safe : etcd_robust.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  refine etcdNetExts_robust_stall ?_
  have Hfs : ∀ m, m ∈ servers d σs ++ (clients d σc ++ nodeMachines d σn) →
      Fs.FsInit (extLocal Fs.fsExt m.2.world) := fun m hm =>
    machines_fsInit Hσs.2 Hσc.2 Hσn.2 Hσs.1 (by simpa [machines, List.append_assoc] using hm)
  by_cases Hd : d.WellFormed
  · have hBoot : EtcdBootCAt (fun d' => d'.NoMaint ∧ d'.cfg.auth = d.cfg.auth ∧ lmOf d' = lmOf d) := by
      cases ha : d.cfg.auth
      · cases hm : lmOf d with
        | none => exact Skel.etcdBootCOff_retention Skel.distCorruptLinks_law_holds
        | mono => exact Skel.etcdBootCOff_mono Skel.distCorruptLinks_law_holds
        | revocable => exact Skel.etcdBootCOff_revocable Skel.distCorruptLinks_law_holds
      · apply Skel.etcdBootCMode_of_serve true (lmOf d) Skel.distCorruptLinks_law_holds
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
    · exact etcdBootC_maint d Hd hm σs σc σn hp Hfips Hmux hb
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

#print axioms etcd_safe

end Perennial.EtcdGrove.etcd_dist
