/- Lean-first (no Rocq counterpart).

# `mvccfull`: the top-level robustness result, proved

`mvccfull_robust`, stated in
`Spec/github_com/mit_pdos/etcd_grove/examples/mvccfull/TopLevelRobustness.lean`,
from the example's closed theorem (`Results.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.mvccfull.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.mvccfull.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.EnvTransfer

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

set_option synthInstance.maxSize 4096

set_option synthInstance.maxHeartbeats 400000

namespace Perennial

namespace EtcdGrove

open Iris Iris.BI

section adequacy

attribute [local instance] etcdFsExts etcdFsExtsStall etcdFsExtsInterp etcdFsExts_hasIdIssue
  etcdFsExts_hasFs etcdFsSemStall etcdFsSemOk etcdFsNoErr etcdFsExts_hasClock

variable [go_gctx : GoGlobalContext]

/-- `mvccfull_robust.spec`
(`Spec/github_com/mit_pdos/etcd_grove/examples/mvccfull/TopLevelRobustness.lean`). -/
theorem mvccfull_robust : mvccfull_robust.spec := by
  intro lctx sem package_sem srv_sem r σ g Hfs HEnv Hbinlog j0 Hr hfips
  refine etcdFsExts_robust_stall ?_
  exact
    Robustness.Robust.of_single_below fun hf n κs t2 σ2 hn Hsteps =>
      (mvccfull_adequate_below
        r hfips σ g hf.1 hf.2.1 Hfs HEnv Hbinlog j0 Hr hf.2.2 mvccfullThreads (Nat.le_refl _) n κs t2 σ2
        Hsteps (by unfold mvccfullSteps at hn; omega)).2

end adequacy
end EtcdGrove
end Perennial

end
