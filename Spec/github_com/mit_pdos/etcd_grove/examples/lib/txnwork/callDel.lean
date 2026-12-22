/- Lean-first (no Rocq counterpart).

`callDel(cli, key, end, prev)` (txnwork.go): a delete of `key` (or of `[key, end)`, or from `key` on:
`delOpts(end)`; a key that is not empty), asking for the previous key-values when `prev` (`prevOpts`,
SCW 11: the update is the delete's without it, `PrevKV` changing no step) through a KV client of `γ` that sends a write once (`kvCli`),
in a context with the request timeout, with the caller's update of `γ`'s state by the delete the client
sends (`delW`), fired at most once: an unknown outcome's output (`errOutM`), or, for the state `σ` the
update fired at (`Q σ`), an output that is, on a store of workload keys (`GoodSt`), the Go model's
output of the delete at `σ` (`mrun` of `delIn` at `gstOf σ`, `mrunL_delIn`). The request fits a gRPC
message (`opSizeOk`). Restated 2026-12-06 (kvscw, #84) over the extended model.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev callDel.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (key e : GoString) (prev : Bool) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  key ≠ [] → opSizeOk (opDeleteModel key (delOptsM e)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCli cl api γ ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.deleteRange (delW key e)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) }}
    (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callDel)) (Val #cl))
      (Val #key)) (Val #e)) (Val #prev))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ (σ : KVState) (ym : OutM), Q σ ∗ outOwn y ym ∗
        ⌜GoodSt (gstOf σ) → ym = (mrunL (delIn key e prev) (gstOf σ)).2.1⌝) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
