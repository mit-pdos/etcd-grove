/- Lean-first (no Rocq counterpart).

`callTxn(cli, in)` (txnwork.go): `in`'s top transaction, its nested ones at every depth (`opsOf`), sent
through a KV client of `γ` (`kvCli`) as `cli.Txn(ctx).If(..).Then(..).Else(..).Commit()` in a context with
the request timeout; the request `txW m` (`txnWireOf (txnOfIn m)`, `TxnCallDefs.lean`) within protobuf's
depth and, if the handler's check accepts it and it is read-only, with no get naming a revision
(`txnModelIn`: its results are then the run's, `txnRespsAt.run`), fitting a
gRPC message, its operations and comparisons ones `Gen` draws (`ChkOk`), with the caller's update of
`γ`'s state (`txnUpd`: none if the handler's check refuses the request). Its output: an unknown
outcome's (`errOutM`); `Fail 1` with the update fired at a state where etcd's apply refuses it
(`txnRefusedAt`: a flagged put of a missing key on the taken path); `Fail 2`/`Fail 3` with the handler's
check refusing it with that description (no update fired); or, at the state `σ` the update fired at
(`txnResAt`), the reply's revision and verdict and the results `txnRes` reads off its responses
(`txnResL`), the reply the server's run of `txW m` at `σ` (`txnOkAt`). Stated at the wire level: the
comparison with the Go model (`mrunL`) is `call`'s. Written 2026-12-06 (kvscw, #84), replacing the old
model's (`decIn`, `callUpd`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnCallDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev callTxn.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  ChkOk m → txnDepthOk (txW m) →
  (txnRefusal (txW m) = none →
    (txn.txnReadonly (txW m) = true → txnModelIn (txW m))) →
  txnSizeOk (txW m) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCli cl api γ ∗ txnUpd γ (txW m) Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callTxn)) (Val #cl))
      (Val #x))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      (∃ σ : KVState, Q σ ∗ outOwn y (failOutM (W64 1)) ∗ ⌜txnRefusedAt (txW m) σ⌝) ∨
      (outOwn y (failOutM (W64 2)) ∗ ⌜∃ e : v3rpc.CheckErr,
        txnRefusal (txW m) = some e ∧ e.desc = go_etcd_io.etcd.cache.v3.dupKeyDesc⌝) ∨
      (outOwn y (failOutM (W64 3)) ∗ ⌜∃ e : v3rpc.CheckErr,
        txnRefusal (txW m) = some e ∧ e.desc = go_etcd_io.etcd.cache.v3.tooManyOpsDesc⌝) ∨
      ∃ (σ : KVState) (ok : Bool) (ms : List OpRespM) (rv : w64), txnResAt (txW m) Q σ ∗
        outOwn y { zOut with rev := rv, ok := ok, res := txnResL m (topTxL m) ok ms } ∗
        ⌜txnOkAt (txW m) σ ok ms rv⌝) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
