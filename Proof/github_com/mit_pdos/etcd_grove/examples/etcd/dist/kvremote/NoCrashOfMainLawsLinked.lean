/- **`etcd_kv_safe_nocrash` over both of a member's arms** (mainarm, 2026-12-28; plan piece J; Lean-first). Every run with all machines
stable is a run of `etcd_robust.direct`'s crashing members (`RobustWithAssumption.all_stable`), so kvremote's no-crash theorem follows from
the crash theorem over the one open law (`etcd_direct_of_hostLaw`, `crash/m1/Results.lean`), with no no-crash proof of etcd's own `main`
(`server.distEtcdMainNC.law`; zeldovich, #102 8144704332). `etcd_kv_safe_nocrash` is this theorem at the law's proof. Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.TopLevelRobustness

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist
open Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

theorem etcd_kv_safe_nocrash_of_hostLaw (hhost : netutil.GetDefaultHost.law) : etcd_kv_safe_nocrash.spec := by
  intro _ _ _ _ _ d hscope boot Hbf Henv σs σc σn g Hσs Hσc Hσn HEnv Hbinlog Hfips Hmux
  have hn : d.NoMaint := by
    rintro ⟨w, hw, hk⟩
    rw [hscope.1 w hw] at hk
    exact absurd hk (by decide)
  have h := (etcd_direct_of_hostLaw hhost d boot Hbf Henv σs σc σn g Hσs Hσc
    (fun h => (h hn).elim) Hσn HEnv Hbinlog Hfips Hmux).all_stable
  simpa [machines, List.append_assoc] using h

#print axioms etcd_kv_safe_nocrash_of_hostLaw

end Perennial.EtcdGrove.etcd_dist
