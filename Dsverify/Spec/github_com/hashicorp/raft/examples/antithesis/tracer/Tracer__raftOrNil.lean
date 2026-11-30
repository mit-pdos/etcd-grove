/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.raftOrNil`'s spec.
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

/-- `t.raftOrNil()`: nil before `Attach`, the server's `*Raft` after (at raft's context with `NewRaft`'s names);
(helper rp) never nil once the caller knows `Attach` has run (`dn = true`, `attDone`); (helper lcd) with the role
observer registered (`obsRegW`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.raftOrNil.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (dn : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗
      (⌜dn = true⌝ -∗ attDone t tc γa) }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"raftOrNil")) (Val #()))
  {{ (r : Loc), RET #r; ⌜r = null ∧ dn = false⌝ ∨ ⌜r ≠ null⌝ ∗ ∃ nm : github_com.hashicorp.raft.RNames,
      github_com.hashicorp.raft.isRaft r tc.γ { tc.rc with names := nm } tc.i ∗ github_com.hashicorp.raft.obsRegW tc.rc }}

end spec

end Perennial
