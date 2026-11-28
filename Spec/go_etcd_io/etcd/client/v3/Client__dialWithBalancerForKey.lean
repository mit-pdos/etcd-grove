/-
`c.dialWithBalancerForKey(ctx, key, r, endpoints, dopts...)` (`client/v3/client.go`, etcd-io/etcd#21765: `dialWithBalancer`'s body, for a channel key and a resolver of the caller's). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `c.dialWithBalancerForKey(ctx, key, r, endpoints)` on a client `New` builds (as
`dialWithBalancer.spec`: `retryClientOk`, its configuration, token bundle and credentials, read-only),
for any context and channel key, with the endpoints `eps` (a slice the caller owns; plain, at least
one) and etcd's resolver `r`, not dialed, with them: an etcd connection to the servers at `eps`
(`isEtcdConnG`), whose attempts carry no token or one meeting `P` (`connTokOk`), or an error. -/
abbrev Client.dialWithBalancerForKey.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (cr : GoInterface) (ctx : GoInterface) (key : GoString) (r : Loc)
    (esl : GoSlice) (eps : List GoString) (atb : GoInterface)
    (P : GoString → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗
      noProxyOptsAt cfg.DialOptions' n ∗
      clientF c go!"authTokenBundle" ↦□ atb ∗ (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗ clientF c go!"creds" ↦□ cr ∗
      esl ↦* eps ∗ ⌜plainEndpoints eps⌝ ∗ etcdResolverOwn r eps) }}
    (App (App (App (App (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"dialWithBalancerForKey"))
      (Val #ctx)) (Val #key)) (Val #r)) (Val #esl)) (Val #slice.nil))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isEtcdConnG c conn eps ∗ connTokOk conn P ∗ ⌜conn ≠ null⌝) ∨
        ⌜err ≠ GoInterface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
