/-
**The landing gate, discharged** (#99 gate (C), 2026-12-19): `distCorruptLinks.law` (`FreshLawGuardedLinked.lean`, the #99
premises at every dist machine's instances) from `CorruptionCheck.corruptLinks_law_holds` (`CorruptLawsLinked.lean`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLawsLinked

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Robustness Net

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The #99 premises hold at every dist machine's instances.** -/
theorem distCorruptLinks_law_holds : distCorruptLinks.law := by
  intro _ _ _ _ _ _ _ _ _ G L
  exact CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)

/-- **The #99 premises at a dist member's instances and global state, at every local state** (the form
`clusterStartDCC_none` and `member_boot_*` take). -/
theorem corruptLinksAtD [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] :
    ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF) :=
  fun L => CorruptionCheck.corruptLinks_law_holds (hG := ⟨G, atCtx L⟩)

end Perennial.EtcdGrove.etcd_dist.Skel

end
