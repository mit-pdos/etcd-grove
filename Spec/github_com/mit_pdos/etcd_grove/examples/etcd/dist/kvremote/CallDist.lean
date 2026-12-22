/- Lean-first (no Rocq counterpart).

`txnlin.Call(cli, input)` **across machines** (`examples/lib/txnwork/txnwork.go`): the call a kv
client machine makes (`kvremote.Node`'s operation), through its own clientv3 client of the cluster's
endpoints. txnwork's `Call.spec` with its client (`kvCli cl api γ ∗ sortNamesOk`) replaced by the cluster
view's client facts, `kvClientAt cl api eps V Γ` (`dist/KVClientDist.lean`: `New`'s client `cl` of the
endpoints `eps`, its `KV` field the `*kv` `api`, every endpoint a member of the view `Γ`), and its update at
the cluster's KV names `Γ.kv` (`callUpdM`). The post is `Call.spec`'s. For a cluster with auth off
(`Γ.auth = false`). Restated 2026-12-06 (kvscw-tw21, #84) over txnwork's `Call.spec`.

Proved in `Proof/.../dist/kvremote/CallDist.lean` from `Call.spec` (the client's `kvCli` of the view,
`kvCli_of_kvClientAt`; `sortNamesOk` from the packages' facts).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Call

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Net github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove.etcd_dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev Call_dist.spec : Prop :=
  ∀ [go_etcd_io.etcd.cache.v3.Assumptions] [π : NetProtoGS]
    (cl api : Loc) (eps : List GoString) (V : client.WEnv GF) (Γ : DistView) (x : Input) (m : InM)
    (Q : KVState → IProp GF),
  Γ.auth = false →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty → GenIn m →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      (inOwn x m ∗ kvClientAt cl api eps V Γ ∗ callUpdM Γ.kv m Q) }}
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
