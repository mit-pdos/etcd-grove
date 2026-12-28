/- Every run with all machines stable is also a run with a crashable
prefix of the same machines. No condition on the workload is needed. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.TopLevelRobustness

@[expose] public section

namespace Perennial.Robustness

variable [GooseExts] [GooseSemantics] [GoGlobalContext]

/-- With an empty boot list, a crash would require an impossible lookup. -/
theorem DistCrashNstepsBelowWith.of_stable {A : Assumption} (boots : List Expr)
    {T n : Nat} {c c' : DistCfg} {κs : List Observation}
    (h : DistCrashNstepsBelowWith A [] T n c κs c') :
    DistCrashNstepsBelowWith A boots T n c κs c' := by
  induction h with
  | refl c hc => exact .refl c hc
  | step hc hs ha _ ih => exact .step hc hs ha ih
  | crash _ _ hb _ _ _ _ => simp at hb

theorem RobustWithAssumption.all_stable [GoLocalContext] {A : Assumption}
    {crashing stable : List (Expr × state)} {g : GlobalState} {threads bound : Nat}
    (h : RobustWithAssumption A crashing stable g threads bound) :
    RobustWithAssumption A [] (crashing ++ stable) g threads bound :=
  fun hf hg hl n κs c hs hn => h hf hg hl n κs c (hs.of_stable _) hn

end Perennial.Robustness

namespace Perennial.EtcdGrove.etcd_dist
open Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- Preserve the machine order, environment and bounds of the crash theorem. -/
theorem etcd_safe_nocrash_of_crash (h : etcd_robust.spec) : etcd_robust_nocrash.spec := by
  intro _ _ _ _ _ _ d boot Hbf dboot Hdbf Henv σs σc σn g σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  have H := (h d boot Hbf dboot Hdbf Henv σs σc σn g σd σz Hσd Hσz plan Hplan Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux).all_stable
  rwa [← List.append_assoc] at H

end Perennial.EtcdGrove.etcd_dist
end
