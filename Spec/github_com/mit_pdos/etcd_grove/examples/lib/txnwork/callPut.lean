/- Lean-first (no Rocq counterpart).

`callPut(cli, key, val, ign, prev)` (txnwork.go): a put of `key ↦ val` with the flags `ign` (`putOpts(ign)`:
`IgnoreValue`, `IgnoreLease`; a word `Gen` draws, `0 ≤ ign < 4`), asking for the previous key-value when
`prev` (`prevOpts`, SCW 11: the update is the put's without it, `PrevKV` changing no step) through a KV client of `γ` that sends a
write once (`kvCli`), in a context with the request timeout, with the caller's update of `γ`'s state by
the put the client sends, fired at most once: an unknown outcome's output (`errOutM`), or, for the
state `σ` the update fired at (`Q σ`), the Go model's output of the put at `σ` (`mrun` of `putIn` at
`gstOf σ`: the next revision and, when `prev`, the key's key-value at `σ`, or the key-not-found refusal `Fail 1` when the server refuses the put at
`σ`, `mrunL_putIn`). The request fits a gRPC message (`opSizeOk`). Restated 2026-12-06 (kvscw, #84)
over the extended model (until then `linkv.putOp`'s plain put and `clientWriteOnce`'s client).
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
abbrev callPut.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (key val : GoString) (ign : w64) (prev : Bool)
    (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  0 ≤ sint.Z ign ∧ sint.Z ign < 4 → opSizeOk (opPutModel key val (putOptsM ign)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (kvCli cl api γ ∗
      AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γ (kvOpStep (.put (putWireOf (opPutModel key val (putOptsM ign)))) σ) ∗ ⌜kvRoom σ⌝,
          COMM Q σ }>) }}
    (App (App (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.callPut)) (Val #cl))
      (Val #key)) (Val #val)) (Val #ign)) (Val #prev))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ σ : KVState, Q σ ∗ outOwn y (mrunL (putIn key val ign prev) (gstOf σ)).2.1) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
