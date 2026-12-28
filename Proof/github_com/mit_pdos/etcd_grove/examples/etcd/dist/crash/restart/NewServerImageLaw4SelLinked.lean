/- Lean-first (no Rocq counterpart).

**The selected restart's `Start` at a quarter of `cur`, linked** (zeldovich-4; codex-1 #92 7692260028): the run caller at
the selected link. `run` takes the two `applyAll` jobs at its link, raw-map predicate and share
(`StartLentLinked.wp_runL_of_jobs`'s `hAB`/`hAS`); at `(stageLink γil, stagePr, some (1/4))` the batch is
`selectedBatchWQ` (no assumed `hNormal`) and the snapshot arm `selectedSnapWQ` over the crash arm of `applySnapshot` at
the same instance, the one input still missing (`hSnapSel`, codex-1's selected producer: stated as a hypothesis here).
That gives `Start.spec` at the selected instance (`wp_StartL_of_run`) at every mode of the ticket seam the backend open
chose (`builtRE`'s `T`, ledger 2026-12-14 "The restart built row binds its ticket seam"), and so, through
`NewServerImageLaw4Sel.newServer_law_imageSel` at those `tickets`, `Robust.MemberDiskI.newServer.law` (the parent).
The default path (`wp_StartL`, `newServer_law_image`) is untouched. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section law4SelLinked

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- The selected restart's mode at the ticket seam `tickets γA` the backend open chose (`builtRE`'s `T`). -/
abbrev selMode (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat) : SrvLent etcdDistGF :=
  ((KS L γw γd γf).withTickets (tickets γA L γw γd γf)).modeAt s c0

/-- **The crash arm of `applySnapshot` at the selected instance, at every ticket mode** (`hSnapSel`, the one assumed
input; codex-1's selected producer). -/
abbrev snapSel.law (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    (Inst : SelInst (GF := etcdDistGF) := selInstDef) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat),
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    SrvLent.startOkI (hG := hG) (Inst γA L γw γd γf) (selMode KS tickets L γw γd γf γA s c0) →
      EtcdServer.applySnapshot.specSnapM (GF := etcdDistGF) (hG := hG)
        (some (selMode KS tickets L γw γd γf γA s c0)) (stageLink γil) (some (1 : Qp).half.half) stagePr
        (Inst γA L γw γd γf)

end law4SelLinked

end Skel
end etcd_dist
end EtcdGrove
end Perennial
