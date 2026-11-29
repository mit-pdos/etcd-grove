/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `[a EXCEPT ![k] = v]`: `setStr` (a new slice; `a` itself for `k < 0`).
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

/-- `[a EXCEPT ![k] = v]`: `setStr` (a new slice; `a` itself for `k < 0`). -/
abbrev setStr.spec : Prop :=
  ∀ (a : GoSlice) (xs : List Str) (k : w64) (v : Str),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO a xs ∗
      ⌜sint.Z k < xs.length⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.setStr)) (Val #a)) (Val #k)) (Val #v))
  {{ (out : GoSlice), RET #out; strsRO out (setStr xs (sint.Z k) v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
