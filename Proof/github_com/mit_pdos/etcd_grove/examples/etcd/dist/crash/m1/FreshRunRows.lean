/- The fresh constructor produces these rows and the run loop consumes them.
Keep their definitions independent of both proofs. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingHooks
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CISaved

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcd_dist.Skel
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

abbrev crFreshTMt (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → TMFam GF :=
  fun cl tag => freshClaimRow cl tag lw (IrB tag) (QB tag)

abbrev crFreshTMht (lw : GName) (IrB : Option Nat → backend.BNames → IProp GF)
    (QB : Option Nat → backend.BNames → w64 → IProp GF) : Cluster → Option Nat → ApplyNames → TMFam GF :=
  fun cl tag => heldClaimRow (freshRtMeta cl tag lw) lw (IrB tag) (QB tag)

namespace etcd_dist.Skel

/-- A fresh member has no recovered entries and sealed the zero index.
Publication gives the remaining persistent evidence for the writer. -/
def freshBootSeed (gBoot lw : GName) (_ : ApplyNames) (γn : RNNames GF) : IProp GF :=
  iprop(⌜γn.a0.length = 0⌝ ∗ bootSeal gBoot (W64 0) ∗ latePublished lw)

instance freshBootSeed_persistent (gBoot lw : GName) (γ : ApplyNames) (γn : RNNames GF) :
    Persistent (freshBootSeed (GF := GF) gBoot lw γ γn) := by
  unfold freshBootSeed; infer_instance

end etcd_dist.Skel
end Perennial.EtcdGrove
