/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `collector.Collector.fits`'s spec.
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

/-- `s.fits(ev)` on the collector's state `cs` and a report holding `ev`: `fitsB cs ev` (not full, `ev`'s
numbers within the bound, `Event.NumsOk`, and its weight `fitsW ev`, the checker's `Event.weight`
(`fitsW_nat`), below what is left of the bound), the weight raised by it if so (`fitsAfter`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.collector.Collector.fits.spec : Prop :=
  ∀ (s : Loc) (cl : CollPtrs) (cs : CollState) (e : Loc) (ev : Event),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.collector ∗ collectorOwn s cl cs ∗ eventRO e ev }}
    (App (Val #(methods (go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.collector.Collector.ty) go!"fits" #s)) (Val #e))
  {{ RET #(fitsB cs ev); collectorOwn s cl (fitsAfter cs ev) }}

end spec

end Perennial
