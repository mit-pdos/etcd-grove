/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `SubSeq(s, m, n)`: `subSeq`, where defined (elsewhere: an `EvalError`).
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

/-- `SubSeq(s, m, n)`: `subSeq`, where defined (elsewhere: an `EvalError`). -/
abbrev SubSeq.spec : Prop :=
  ∀ (sl : GoSlice) (l : List Entry) (m n : w64) (r : List Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO sl l ∗
      ⌜subSeq l (sint.Z m) (sint.Z n) = .ok r⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.SubSeq)) (Val #sl)) (Val #m)) (Val #n))
  {{ (u : GoSlice), RET #u; logRO u r }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
