/-
Lean-first (no Rocq counterpart).

`antithesis.Register`'s spec (#68 H2, 2026-11-30): the traced deployment's generated codec
registration (`examples/antithesis/rpc_model_gen.go`), as the kit's (`hraftnet/Register.lean`).
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.CodecDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.Assumptions]
variable [net.rpc.Assumptions]

open github_com.hashicorp.raft.examples.antithesis

/-- `Register()`: the traced deployment's generated codec (`antCodec`) registered with net/rpc, from
net/rpc's unregistered codec state (`SetCodec`'s premise). -/
abbrev github_com.hashicorp.raft.examples.antithesis.Register.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗
      (∃ γm, sync.isMutex γm (globalAddr net.rpc.codecMu) (net.rpc.codecInv (GF := GF))) ∗ net.rpc.codecUnset }}
    (App (Val (@! Register)) (Val #()))
  {{ RET #(); net.rpc.codecSet (antCodec (GF := GF)) }}

end spec

end Perennial
