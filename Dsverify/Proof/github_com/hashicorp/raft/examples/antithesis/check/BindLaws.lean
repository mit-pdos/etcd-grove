/-
Lean-first (no Rocq counterpart).

# Laws the proofs of `binding.go`'s functions share (#68 H1 P2, 2026-11-29)

Small facts about `Rep.lean`'s predicates the binding's proofs (group P2) use beyond `StateLaws.lean`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- The nil slice holds the empty log (a `Fact`'s `Entries` left zero). -/
theorem logRO_nil : ⊢ logRO (GF := GF) slice.nil [] := by
  iunfold logRO
  iexists []
  isplitr
  · iapply ownSlice_nil
  ipureintro; exact .nil

end laws

end HraftCheck
end EtcdGrove
end Perennial
