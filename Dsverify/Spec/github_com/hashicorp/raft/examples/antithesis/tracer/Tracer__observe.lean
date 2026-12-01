/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.observe`'s spec.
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

/-- (helper tx) `t.observe(o)`: the role observer's filter. For an observation of raft's new role `st`
(with its quarter of the role, `obsRole`), the reply in flight reported if raft gave it (`flushReply`), then
the role (the caller's `obsLaw`); anything else is ignored. It returns `false` (keeps nothing) and gives
back what raft lent. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.observe.spec : Prop :=
  ∀ (t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (ob r : Loc) (d : GoInterface)
    (s : github_com.hashicorp.raft.proto.SState) (st0 : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTracer t tc γa ∗ obsLaw tc ∗ ob ↦ github_com.hashicorp.raft.Observation.mk r d ∗
      github_com.hashicorp.raft.obsArg tc.γ tc.rc.hk tc.i s d ∗ github_com.hashicorp.raft.obsRole tc.rc tc.i st0 false d s.term }}
    (App (Val (t @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.Tracer.ty @!! go!"observe")) (Val #ob))
  {{ RET #false; ob ↦ github_com.hashicorp.raft.Observation.mk r d ∗
      github_com.hashicorp.raft.obsArg tc.γ tc.rc.hk tc.i s d ∗ github_com.hashicorp.raft.obsRole tc.rc tc.i st0 true d s.term }}

end spec

end Perennial
