/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 64-66 `AckFact`: `ackFact`, where the request has the fields it reads (else an `EvalError`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- B 64-66 `AckFact`: `ackFact`, where the request has the fields it reads (else an `EvalError`). -/
abbrev AckFact.spec : Prop :=
  ∀ (src dst : Str) (rp : Loc) (r : Req) (f : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      reqPtrRO rp r ∗
      ⌜numOk r.prevLogIndex ∧ (r.entries.length : Int) < numBound ∧ ackFact src dst r = .ok f⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.AckFact)) (Val #src)) (Val #dst)) (Val #rp))
  {{ (g : G.Fact), RET #g; factRO g f }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
