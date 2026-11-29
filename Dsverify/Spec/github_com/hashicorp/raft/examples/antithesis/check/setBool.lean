/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `setBool(a, k, v)`: `setBool`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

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

/-- `setBool(a, k, v)`: `a` itself for `k < 0`, else a new slice, `a` with element `k` replaced
(`setBool`, `setAt`). -/
abbrev setBool.spec : Prop :=
  ∀ (a : GoSlice) (xs : List Bool) (k : w64) (v : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗ boolsRO a xs ∗ ⌜sint.Z k < xs.length⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.setBool)) (Val #a)) (Val #k)) (Val #v))
  {{ (out : GoSlice), RET #out; boolsRO out (setBool xs (sint.Z k) v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
