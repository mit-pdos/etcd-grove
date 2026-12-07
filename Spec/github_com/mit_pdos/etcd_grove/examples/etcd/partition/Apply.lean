/- Lean-first (no Rocq counterpart).

`Apply(clis, input)` (`examples/etcd/partition/linkv3p.go`; the partition plan's S3a, 2026-10-20): one
operation through a client of `clis` picked at random (`primitive.RandomUint64 % len(clis)`),
`txnwork.Apply(clis[i], input)` (linkv's `Apply` until 2026-10-20, `notes/linkv3p-txn-plan.md`).
Logically atomic against txnwork's model family as txnwork's `Apply` (`Spec/.../lib/txnwork/Apply.lean`,
whose header explains the triple: lintest's commit-then-answer `decApplySpec` for `txnFam`), in the
form `lintest`'s `Run` takes for the closure `Check` passes: the same triple, over the slice of clients
(read-only, non-empty), each a KV client of some KV names `γk` with the instance's invariant at them
(`clientOk`, `Defs.lean`). Stated under the cache package's assumptions and `errors.As`'s target, as
txnwork's. (Restated 2026-12-06, kvscw-tw20, #84, over the extended model and lintest's (A), as
txnwork's `Apply.spec` was by kvscw-tw18: until then `applySpec`'s form over the old model,
`linkvInOk`, `linkvtxnS`'s step committed with the output, and `clientOk` over `New`'s client of
members.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.partition.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.TxnFam
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_partition

open Iris Iris.BI github_com.anishathalye.porcupine

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.partition.Assumptions]

/-- See the file header. -/
abbrev Apply.spec : Prop :=
  ∀ (γ : etcd_txnlin.LinkvNames) (cls : GoSlice)
    (clis : List Loc),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → clis ≠ [] →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.partition -∗
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 -∗
    cls ↦*□ clis -∗ ([∗list] cl ∈ clis, clientOk γ cl) -∗
    iprop(∀ i : GoInterface,
      {{ etcd_txnlin.genInOk i ∗ levelTok 0 }} <<{ ∀∀ S, etcd_txnlin.linkvState γ S }>>
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.partition.Apply)) (Val #cls))
          (Val #i)) @@ etcd_txnlin.linkvE
      <<{ ∃∃ S', etcd_txnlin.linkvState γ S' }>>
      {{ (o : GoInterface) (d : etcd_txnlin.InM × linkv.Ans etcd_txnlin.OutM), RET #o;
          etcd_txnlin.txnDOk i o d ∗
          ⌜∃ u, etcd_txnlin.tSeq.step S d = some u ∧ ∀ c, S' c → u c⌝ ∗ levelTok 0 }})

end spec

end etcd_partition
end EtcdGrove
end Perennial
