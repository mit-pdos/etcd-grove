/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evBoot`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.Defs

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

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace github_com.hashicorp.raft.examples.antithesis.tracer 

/-- `evBoot(term, voteTerm, voteFor, first, last, lastTerm)` (`evBootV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evBoot.spec : Prop :=
  ∀ (term : w64) (voteTerm : w64) (voteFor : GoString) (first : w64) (last : w64) (lastTerm : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer }}
    (App (App (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evBoot)) (Val #term)) (Val #voteTerm)) (Val #voteFor)) (Val #first)) (Val #last)) (Val #lastTerm))
  {{ (p : Loc), RET #p; eventOwn p (evBootV term voteTerm voteFor first last lastTerm) }}

end spec

end Perennial
