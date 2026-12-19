/-
`outsideNamespace(eps)` (`examples/etcd/dist/client/kv.go`, etcd-grove#100): the number of keys of the
store outside the kv workload's namespace, `[\x00, ns/)` and `[ns0, ∞)` (`countRange` twice), through a
client of the endpoints `eps` of its own, and whether both reads returned. Lean-first (no Rocq counterpart).

**The triple:** from the endpoints (read-only) and the orchestrator's read share `nsReadShare eps` (the
cluster's view, auth off, every endpoint a member's, the read update of its KV whose result is `NsKeys`:
every key under the namespace), `outsideNamespace` returns `(0, true)` or `(_, false)`: so `RunKV`'s check
`ok && n != 0` never panics. The pure premises are `newClient`'s and the request context's (`RunPutGet`'s).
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

/-- See the file header. -/
abbrev outsideNamespace.spec : Prop :=
  ∀ [π : NetProtoGS] (eps : GoSlice) (addrs : List GoString),
  Nonempty (WEnv GF) → threadBound GF ≤ 2 ^ 30 → plainEndpoints addrs →
  errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client ∗
      levelTok 0 ∗ eps ↦*□ addrs ∗ nsReadShare addrs }}
    (App (Val (@! client.outsideNamespace)) (Val #eps))
  {{ (n : w64) (ok : Bool), RET (PairV #n #ok); levelTok 0 ∗ ⌜ok = true → n = W64 0⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
