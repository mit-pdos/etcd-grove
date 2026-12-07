/- Lean-first (no Rocq counterpart).

`Apply(cli, input)` (`examples/lib/txnwork/txnwork.go`): one operation through a KV client `cli` of `γk`
that sends a write once (`kvCli`, with the sort enumerations' names its gets check, `sortNamesOk`),
logically atomic against txnwork's model family (`txnFam`, `TxnFam.lean`: the decodings `(input, answer)`
stepped by `tSeq`), in lintest's commit-then-answer form (`decApplySpec`, `Proof/.../lintest/Defs.lean`)
for the closure `Check` passes, `func(input any) any { return Apply(cli, input) }`:

  `{{ genInOk i ∗ levelTok 0 }} <<{ ∀∀ S, linkvState γ S }>> Apply(cli, i) @@ linkvE
     <<{ ∃∃ S', linkvState γ S' }>>
     {{ (o) (d), RET #o; txnDOk i o d ∗ ⌜∃ u, tSeq.step S d = some u ∧ S' ⊆ u⌝ ∗ levelTok 0 }}`

At its linearization point it commits the library's state `S'` (the state step, which the answer does
not change); at its return it gives the decoding `d` of its input and output (`txnDOk`), which the model
steps from the committed-at state `S` to a superset of `S'` (an answer chosen after the commit: a
range's reply orders a sort's ties after the read). Over the library's state `linkvState γ S`, whose
other half is in the instance's invariant `linkvInv γ γk` with the server's `etcdKV` (`Inv.lean`). The
mask `linkvE` is the server's invariants open where it fires a client's update and the instance's. The
input is one `Gen` may return (`genInOk`: a boxed `Input` holding a model input with `GenIn`).

Premises: the packages' facts and `errors.As`'s target (the client's context lemma). Restated
2026-12-06 (kvscw-tw18, #84) over the extended model and lintest's (A) (until then `applySpec`'s form
over the old model, `linkvtxnS`'s step committed with the output, through `New`'s client of members `ms`:
`isNewClient`, `clientWriteOnce`, `kvRegsAt`, the invariant at each member's KV names).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Inv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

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
abbrev Apply.spec : Prop :=
  ∀ (γ : LinkvNames) (cl api : Loc) (γk : KVNames),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork -∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 -∗
    kvCli cl api γk -∗ sortNamesOk -∗ linkvInv γ γk -∗
    iprop(∀ i : GoInterface,
      {{ genInOk i ∗ levelTok 0 }} <<{ ∀∀ S, linkvState γ S }>>
        (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Apply)) (Val #cl))
          (Val #i)) @@ linkvE
      <<{ ∃∃ S', linkvState γ S' }>>
      {{ (o : GoInterface) (d : InM × linkv.Ans OutM), RET #o;
          txnDOk i o d ∗ ⌜∃ u, tSeq.step S d = some u ∧ ∀ c, S' c → u c⌝ ∗ levelTok 0 }})

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
