/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.Collector.Report`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Proto

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.collector.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.collector EtcdGrove.HraftCollect

/-- `s.Report(r, ack)` on a collector of protocol `P` (`isCollector`), the decoded report `R` at `r`
(its event holding `ev`, registered: `P.sent`) and the answer `ack`: an error (`errors.New(refusedMsg)`, `newErr`: refused: a node that is
no server, a report out of sequence, or past the checker's bounds), or nil with the receipt: accepted,
`taken` (the checker took it, without a verdict: `AcceptLaw`, so no panic), or not accepted and
`taken` (a resend: `DupLaw`) or `stale` (an older generation: `StaleLaw`). `ev.weight < 2^64`: the
event's entry lists are not both of length about `2^63` (`fits` sums the weight in `uint64`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.Collector.Report.spec : Prop :=
  ∀ (P : ReportProto GF) (p r : Loc) (R : github_com.hashicorp.raft.examples.antithesis.tracer.Report) (ev : Event) (ack : Loc) (a : github_com.hashicorp.raft.examples.antithesis.tracer.Ack),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ isCollector P p ∗ r ↦ R ∗ ⌜eventRel R.Ev' ev⌝ ∗ logRO R.Ev'.Entries' ev.entries ∗
      reqRO R.Ev'.Req' ev.req ∗ ack ↦ a ∗ P.sent (uint.nat R.Node') R.Gen' R.Seq' ev ∗
      ⌜P.Laws ∧ ev.weight < 2 ^ 64⌝ }}
    (App (App (Val #(methods (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.collector.Collector.ty) go!"Report" #p)) (Val #r)) (Val #ack))
  {{ (err : GoInterface), RET #err; ∃ a' : github_com.hashicorp.raft.examples.antithesis.tracer.Ack, ack ↦ a' ∗
      (newErr err refusedMsg ∨
       ⌜err = interface.nil ∧ a'.Accepted' = true⌝ ∗ P.taken (uint.nat R.Node') R.Gen' R.Seq' ∨
       ⌜err = interface.nil ∧ a'.Accepted' = false⌝ ∗
         (P.taken (uint.nat R.Node') R.Gen' R.Seq' ∨ P.stale (uint.nat R.Node') R.Gen')) }}

end spec

end Perennial
