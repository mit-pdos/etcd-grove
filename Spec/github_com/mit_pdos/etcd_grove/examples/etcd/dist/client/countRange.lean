/-
`countRange(cli, key, end)` (`examples/etcd/dist/client/kv.go`, etcd-grove#100): a count-only get of
`[key, end)` (`end` `"\x00"`: every key from `key` on) through the client `cli`, with no wrapper, within the
request timeout. Lean-first (no Rocq counterpart).

**The triple:** from `New`'s client `cl` of the cluster's view `Γ` (auth off, `kvClientAt`) and the caller's
persistent read update of the view's KV (`kvReadAu`, a linearizable read), `countRange` returns
`(n, true)` with `n` the number of keys of `[key, end)` in a state `σ` the update fired at (`□ Q σ`), or
`(_, false)` (the get failed). The request fits a gRPC message (`key`, `end` at most `2 ^ 30` bytes).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.NsRead

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- See the file header. -/
abbrev countRange.spec : Prop :=
  ∀ [π : NetProtoGS] (cl api : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (key e : GoString)
    (Q : KVState → IProp GF),
  Γ.auth = false → key.length + e.length ≤ 2 ^ 30 →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ kvClientAt cl api eps V Γ ∗ kvReadAu Γ.kv Q }}
    (App (App (App (Val (@! client.countRange)) (Val #cl)) (Val #key)) (Val #e))
  {{ (n : w64) (ok : bool), RET (PairV #n #ok); levelTok 0 ∗
      (⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ ∃ σ : KVState, □ Q σ ∗
        ⌜n = txn.srvCount (rangeWireOf (opGetModel key (countGetOpts e))) σ.kvs true⌝)) }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
