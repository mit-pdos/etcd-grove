/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.commitIndex`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TracerDefs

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

/-- `t.commitIndex()`: the server's commit index (`0` before `Attach`), with its provenance; (#68 H2b, helper hc: FC2)
at least `k`, given `k`'s lower bound of raft's commit index once `Attach` has run (`attDone`: the read is raft's
`CommitIndex()`), or `k = 0`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.commitIndex.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗
      (⌜k = 0⌝ ∨ attDone t tc γa ∗ github_com.hashicorp.raft.cidxLb tc.rc k) }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"commitIndex")) (Val #()))
  {{ (c : w64), RET #c; github_com.hashicorp.raft.cidxProv tc.γ tc.rc tc.i (uint.nat c) ∗ ⌜k ≤ uint.nat c⌝ }}

end spec

end Perennial
