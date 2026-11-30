/-
Lean-first (no Rocq counterpart). #68 H2 (2026-11-30): `tracer.evSend`'s spec.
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

/-- `evSend(kind, peer, req)` of a request holding `r` (`evSendV`). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.evSend.spec : Prop :=
  ∀ (kind : GoString) (peer : GoString) (req : G.Req) (r : Req),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ reqRO req r }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.evSend)) (Val #kind)) (Val #peer)) (Val #req))
  {{ (p : Loc), RET #p; eventOwn p (evSendV kind peer r) }}

end spec

end Perennial
