/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.Boot`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis.tracer
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

/-- (helper tx) `t.Boot(stable, logs)`: before `NewRaft`, with the stores' contents owned: their term, vote
term, vote, first, last index and last term read and reported (the caller's `bootLaw`); `bootTerm` holds
the stored term; (helper lw) the caller's `Q` from the law; (helper bt) the log store's `FirstIndex()` at `A` is
`fi` (`bootFirstIs`), the contents satisfy the law's `P`, and the law's `Pb` is the caller's. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.Boot.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (xs xl : GoInterfaceOk)
    (ownS : github_com.hashicorp.raft.StableAbs → IProp GF) (Ws : github_com.hashicorp.raft.StableOp → IProp GF)
    (ownL : github_com.hashicorp.raft.LogAbs → IProp GF) (Wl : github_com.hashicorp.raft.LogOp → IProp GF)
    (A : github_com.hashicorp.raft.LogAbs) (B : github_com.hashicorp.raft.StableAbs) (b0 : w64) (tid : Nat)
    (P : github_com.hashicorp.raft.LogAbs → github_com.hashicorp.raft.StableAbs → w64 → Prop) (Pb Q : IProp GF)
    (fi : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ bootLaw tc P Pb Q ∗
      github_com.hashicorp.raft.isStableStore xs ownS Ws ∗ github_com.hashicorp.raft.isLogStore xl ownL Wl ∗
      bootFirstIs xl ownL A fi ∗ ⌜P A B fi⌝ ∗ Pb ∗
      ownS B ∗ ownL A ∗ rtok tid ∗
      t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"bootTerm"] ↦ b0 }}
    (App (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"Boot")) (Val #(GoInterface.ok xs))) (Val #(GoInterface.ok xl)))
  {{ RET #(); ownS B ∗ ownL A ∗ rtok tid ∗ Q ∗
      t.[github_com.hashicorp.raft.examples.antithesis.tracer.Tracer, go!"bootTerm"] ↦ (B.ints.lookup (go!"CurrentTerm" : List w8)).getD (W64 0) }}

end spec

end Perennial
