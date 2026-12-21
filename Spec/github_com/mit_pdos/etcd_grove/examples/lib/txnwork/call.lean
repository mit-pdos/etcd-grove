/- Lean-first (no Rocq counterpart).

`call(cli, in)` (txnwork.go): one operation through a KV client of `γ` that sends a write once
(`kvCli`, with the sort enumerations' names the client's gets check, `sortNamesOk`), for an input `x`
holding a model input `m` `Gen` may return (`inOwn`, `GenIn`), with the update its kind takes
(`callUpdM`, `CallInDefs.lean`: a range's persistent read update or none; a put's or a delete's update
by its step, fired at most once; a transaction's `txnUpd`, none if the handler's check refuses it): an
unknown outcome's output (`errOutM`), or an output `ym` that is either, for a transaction the handler's
check refuses (`staticRef`), the model's answer at every store, which it leaves (no update fired); or,
for the state `σ` the update fired at (`callResM`), unless the check refuses it, one the model allows `m`
at `σ` when `σ`'s store is of workload keys and of lease-`0` key-values (`leaseZ`, SCW 11; `outOkAt`: `outEqualL` against `mrunL`'s, `TStep.ok`'s
premise; a range's and a nested range's ties in any order).

Premises: the packages' facts and `errors.As`'s target (the client's context lemma). Restated
2026-12-06 (kvscw-tw18, #84) over the extended model (until then over the old model's `decIn`/`GenIn`,
`callUpd`/`callRes` and `outAt`, through `New`'s client `isNewClient`, `clientWriteOnce` and the members'
`kvRegsAt`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallInDefs
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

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
abbrev call.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCli cl api γ ∗ sortNamesOk ∗ callUpdM γ m Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.call)) (Val #cl))
      (Val #x))
  {{ (y : Output), RET #y; levelTok 0 ∗ (⌜y = errOutput⌝ ∨
      ∃ ym : OutM, outOwn y ym ∗
        (⌜staticRef m ∧ outShape m ym ∧ ∀ st, (mrunL m st).1 = st ∧ outOkAt m st ym⌝ ∨
          ∃ σ : KVState, callResM m Q σ ∗
            ⌜¬ staticRef m → GoodSt (gstOf σ) → leaseZ σ.kvs →
              outOkAt m (gstOf σ) ym ∧ outShape m ym⌝)) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
