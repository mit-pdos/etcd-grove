/- Lean-first (no Rocq counterpart).

`Call(cli, input)` (txnwork.go): `call` on the input boxed as an `any`, its output boxed: the operation
of a client machine of `examples/lib/remote` (etcd-dist's kv, `examples/etcd/dist/kvremote`), with no
prophecy (the orchestrator's `remote.Do` makes it). `call.spec`, boxed. Restated 2026-12-06
(kvscw-tw18, #84) with `call.spec`.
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
abbrev Call.spec : Prop :=
  ∀ (cl api : Loc) (γ : KVNames) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCli cl api γ ∗ sortNamesOk ∗ callUpdM γ m Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call)) (Val #cl))
      (Val #(boxIn x)))
  {{ (v : GoInterface), RET #v; levelTok 0 ∗ ∃ y : Output, ⌜v = boxOut y⌝ ∗ (⌜y = errOutput⌝ ∨
      ∃ ym : OutM, outOwn y ym ∗
        (⌜staticRef m ∧ outShape m ym ∧ ∀ st, (mrunL m st).1 = st ∧ outOkAt m st ym⌝ ∨
          ∃ σ : KVState, callResM m Q σ ∗
            ⌜¬ staticRef m → GoodSt (gstOf σ) → leaseZ σ.kvs →
              outOkAt m (gstOf σ) ym ∧ outShape m ym⌝)) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
