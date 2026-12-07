/-
kitlibs-check's validation on paxos: the non-vacuity instance of the empty `KitLibs` (paxos's statement
has no premise; KitLibsCheckTest/paxos/KitLibs.lean is the challenge's template as exported).
-/
module

public import KitLibsCheckTest.paxos.Statement

@[expose] public section

noncomputable section

namespace Perennial

namespace github_com.xiang90.paxos.examples.paxosnet

attribute [local instance] Net.netExts Net.netExtsSemantics Net.netExtsInterp Net.netExts_hasNet Net.netExts_hasClock

/-- The non-vacuity instance: the class is empty. -/
theorem kitLibs_nonvacuity : kitLibs.premise := by
  unfold kitLibs.premise
  intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G L
  letI := heapAt G L
  exact ⟨⟩

end github_com.xiang90.paxos.examples.paxosnet
end Perennial
