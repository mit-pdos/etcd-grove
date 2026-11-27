/-
`c.roundRobinQuorumBackoff(waitBetween, jitterFraction, backoffExponent, maxWaitBetween)`
(`client/v3/client.go`; item 5; the last two arguments since etcd-io/etcd#20731, pr-nocrash/etcd-20731).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.cache.v3 (backoffOk)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `c.roundRobinQuorumBackoff(w, j, e, m)` on a client `New` builds (`retryClientOk`): a backoff
function that returns (`backoffOk`). -/
abbrev Client.roundRobinQuorumBackoff.spec : Prop :=
  ∀ (c : Loc) (w : time.Duration) (j : w64) (e : w64) (m : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryClientOk c }}
    (App (App (App (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
      go!"roundRobinQuorumBackoff")) (Val #w)) (Val #j)) (Val #e)) (Val #m))
  {{ (bf : GoFunc), RET #bf; backoffOkT bf }}

end spec

end EtcdGrove
end Perennial
