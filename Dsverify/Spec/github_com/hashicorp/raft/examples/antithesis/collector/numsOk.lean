/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.numsOk`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.collector.Defs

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

/-- `numsOk(ev)` of a report holding `ev`: whether every number of `ev` is within the checker's bound
(`Event.NumsOk`, what the checker's `Stream.Bounded` needs of each report). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.numsOk.spec : Prop :=
  ∀ (e : Loc) (ev : Event),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ eventRO e ev }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.collector.numsOk)) (Val #e))
  {{ (b : Bool), RET #b; ⌜b = decide ev.NumsOk⌝ }}

end spec

end Perennial
