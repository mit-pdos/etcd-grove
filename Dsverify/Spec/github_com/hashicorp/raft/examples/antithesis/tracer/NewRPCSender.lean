/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.NewRPCSender`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SinkDefs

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
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn collSS)

/-- `NewRPCSender(a, timeout, retry)`: a sender to `a`, which serves the report service of `P` in the rpc
world `W`, with the deployment's codec installed. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.NewRPCSender.spec : Prop :=
  ∀ (P : ReportProto GF) (W : net.rpc.RpcWorld GF) (a : GoString) (to re : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ net.rpc.rpcAddr (Gg := hG.goose_globalGS) W a ∗
      ⌜receiptBound GF ≤ 2 ^ 64 ∧ collSS P W a⌝ ∗
      net.rpc.codecSet github_com.hashicorp.raft.examples.antithesis.antCodec }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.tracer.NewRPCSender)) (Val #a)) (Val #to)) (Val #re))
  {{ (s : Loc), RET #s; isRPCSender s P }}

end spec

end Perennial
