/- SCRATCH (hraft-deploy stop point; not to land): the statements compile, and the corollaries at
the kit's old deployment follow from them. -/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.TopLevelRobustness

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.hashicorp.raft.examples.hraftnet

theorem hraft_nocrash_robust_kit_of (h : hraft_nocrash_robust.spec) :
    hraft_nocrash_robust_kit.spec := by
  intro _ _ _ _ _ σ g
  exact h hraft_dist.kitDeployment σ g

theorem hraft_robust_kit_of (h : hraft_robust.spec) : hraft_robust_kit.spec := by
  intro _ _ _ _ _ _ σ g hdir
  refine h hraft_dist.kitDeployment σ g ?_
  intro i hi
  exact hdir (1 + 5 + i) (by omega) (by simp [hraft_dist.kitDeployment] at hi; omega)

end github_com.hashicorp.raft.examples.hraftnet
end Perennial
