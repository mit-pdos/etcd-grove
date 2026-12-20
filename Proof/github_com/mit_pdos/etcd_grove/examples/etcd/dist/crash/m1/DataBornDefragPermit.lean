/- The server cell carries the active backend writer across defrag. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHookMember
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section hook
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF) (eqD : Data → Data → Prop)
    (L : GooseLocalGS GF) (γd γf key : GName) (WLb : Nat → IProp GF)

def runDefragPermitB (B : BNames) : IProp GF :=
  iprop(∃ (g : DataGB) (r : GName × Ino × Option Nat × GName) (ρ : GName),
    dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
    runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
    ⌜B.db.ns = dbNs (config.backendPathOf c.dd)⌝ ∗ runCellFreeB γf key r ρ)

end hook
end Perennial.EtcdGrove.etcd_dist.Skel
end
