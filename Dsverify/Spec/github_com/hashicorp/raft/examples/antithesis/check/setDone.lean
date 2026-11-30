/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `[a EXCEPT ![k] = v]`: `setDone` (a new slice; `a` itself for `k < 0`).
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

/-- `[a EXCEPT ![k] = v]`: `setDone` (a new slice; `a` itself for `k < 0`). -/
abbrev setDone.spec : Prop :=
  ∀ (a : GoSlice) (xs : List (List DoneItem)) (k : w64) (vl : GoSlice) (v : List DoneItem),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      doneRO a xs ∗
      doneItemsRO vl v ∗
      ⌜sint.Z k < xs.length⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.setDone)) (Val #a)) (Val #k)) (Val #vl))
  {{ (out : GoSlice), RET #out; doneRO out (setDone xs (sint.Z k) v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
