/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evReply`'s spec.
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

/-- `evReply(kind, src, req, resp, commit)` of a request holding `r` and a response holding `rs` (`evReplyV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evReply.spec : Prop :=
  ∀ (kind : GoString) (src : GoString) (req : G.Req) (resp : G.Resp) (commit : w64) (r : Req) (rs : Resp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ reqRO req r ∗ ⌜respRel resp rs⌝ }}
    (App (App (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evReply)) (Val #kind)) (Val #src)) (Val #req)) (Val #resp)) (Val #commit))
  {{ (p : Loc), RET #p; eventOwn p (evReplyV kind src r rs commit) }}

end spec

end Perennial
