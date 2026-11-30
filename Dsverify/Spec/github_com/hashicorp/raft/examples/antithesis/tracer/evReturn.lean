/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evReturn`'s spec.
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

/-- `evReturn(kind, peer, req, resp)` of a request holding `r` and a response holding `rs` (`evReturnV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evReturn.spec : Prop :=
  ∀ (kind : GoString) (peer : GoString) (req : G.Req) (resp : G.Resp) (r : Req) (rs : Resp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ reqRO req r ∗ ⌜respRel resp rs⌝ }}
    (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evReturn)) (Val #kind)) (Val #peer)) (Val #req)) (Val #resp))
  {{ (p : Loc), RET #p; eventOwn p (evReturnV kind peer r rs) }}

end spec

end Perennial
