/- **`etcd_kv_safe_nocrash` over both of a member's arms** (mainarm, 2026-12-28; plan piece J; Lean-first). Every run with all machines
stable is a run of `etcd_robust.direct`'s crashing members (`RobustWithAssumption.all_stable`), so kvremote's no-crash theorem follows from
the crash theorem over the open laws (`etcd_direct_of_mainLaws`, `crash/m1/Results.lean`), with no no-crash proof of etcd's own `main`
(`server.distEtcdMainNC.law`). `etcd_kv_safe_nocrash` is this theorem once the laws are proved. Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.TopLevelRobustness

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

theorem etcd_kv_safe_nocrash_of_mainLaws (hhost : netutil.GetDefaultHost.law) (hMO : Skel.Stage1.distMainOpen.law)
    (hMOm : distMainOpenMaint.law) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d _ boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  have h := (etcd_direct_of_mainLaws hhost hMO hMOm d boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux).all_stable
  simpa [machines, List.append_assoc] using h

#print axioms etcd_kv_safe_nocrash_of_mainLaws

end Perennial.EtcdGrove.etcd_dist
