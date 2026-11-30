/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 50-54 `SnapReq(q)`: `State.snapReq`, where defined (a fresh `*Req`, owned).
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

/-- B 50-54 `SnapReq(q)`: `State.snapReq`, where defined (a fresh `*Req`, owned). -/
abbrev State.SnapReq.spec : Prop :=
  ∀ (p : Loc) (s : State) (qp : Loc) (q r : Req),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      reqPtrRO qp q ∗
      ⌜s.snapReq q = .ok r⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"SnapReq")) (Val #qp))
  {{ (u : Loc), RET #u; reqPtrOwn u r }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
