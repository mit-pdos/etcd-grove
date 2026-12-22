/- Lean-first (no Rocq counterpart).

`txnlin.Call(cli, input)` **through the namespace wrapper** (etcd-grove#100): `kvremote.NodeNS`'s operation,
its client's `KV` a view under `nsPfx` (`kvCliNs`). txnwork's `Call.spec` with `kvCli` replaced by `kvCliNs`,
`callUpdM` by `callUpdNs` (the updates at the prefixed requests) and `callResM` by `callResNs`; the model's facts
hold at the view of the raw state `σ` the update fired at (`gstOf (viewSt nsPfx σ)`), when every key of `σ` is
under the namespace (`NsKeys σ`, which the caller's `Q` carries).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsView
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev Call_ns.spec : Prop :=
  ∀ (cl : Loc) (γ : KVNames) (R : Int → IProp GF) (x : Input) (m : InM) (Q : KVState → IProp GF),
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvCliNs cl γ R ∗ sortNamesOk ∗ callUpdNs γ R m Q) }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call)) (Val #cl))
      (Val #(boxIn x)))
  {{ (v : GoInterface), RET #v; levelTok 0 ∗ ∃ y : Output, ⌜v = boxOut y⌝ ∗ (⌜y = errOutput⌝ ∨
      ∃ ym : OutM, outOwn y ym ∗
        (⌜staticRef m ∧ outShape m ym ∧ ∀ st, (mrunL m st).1 = st ∧ outOkAt m st ym⌝ ∨
          ∃ σ : KVState, callResNs m Q σ ∗
            ⌜NsKeys σ → ¬ staticRef m → GoodSt (gstOf (viewSt nsPfx σ)) → leaseZ σ.kvs →
              outOkAt m (gstOf (viewSt nsPfx σ)) ym ∧ outShape m ym⌝)) }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
