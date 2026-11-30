/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.RPCSender.Send`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs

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
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

/-- `s.Send(p)`: delivers the registered report `va` (`p` read-only, the report fitting the wire), resending
it until the collector acknowledges it (`sendOk`); it never returns otherwise. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender.Send.spec : Prop :=
  ∀ (s : Loc) (P : ReportProto GF) (p : Loc) (w : github_com.hashicorp.raft.examples.antithesis.tracer.Report) (va : ReportV),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isRPCSender s P ∗ p ↦□ w ∗
      reportOwn w DfracDiscarded va ∗ P.sent (uint.nat va.node) va.gen va.seq va.ev ∗ ⌜repFits va⌝ }}
    (App (Val (s @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender.ty @!! go!"Send")) (Val #p))
  {{ RET #(); sendOk P va }}

end spec

end Perennial
