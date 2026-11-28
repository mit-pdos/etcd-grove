/-
`c.dialWithContext(ctx, key, targetEndpoint, creds, dopts...)` (`client/v3/client.go`; item 5): the
dial (`c.dial(creds, dopts...)` until etcd-io/etcd#21765, which names the target by the channel key
and the given endpoint). Lean-first (no Rocq
counterpart).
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

/-- `c.dialWithContext(ctx, key, targetEndpoint, creds, dopts...)` on a client `New` builds
(`retryClientOk`; its configuration `cfg` with no dial options of the caller's but `n` of
`WithNoProxy()`'s, `noProxyOptsAt`, appended last; its token bundle, if any, read-only, with its
tokens `""` or meeting `P` (`tokenBundleInv`)), for any context and channel key (the target's path
only: since etcd-io/etcd#21765 `etcd-endpoints://0x<n>/<key>/<authority>`, `ctx` unused since #21832)
and a plain target endpoint (until then the client's first endpoint, read from its `endpoints`), with
the one option `WithResolvers(rb)` of a resolver of etcd's scheme to the plain endpoints `eps`, at
least one (taken): an etcd connection to the servers at `eps` (`isEtcdConnG`: the retry interceptor
installed, its contract once the client is ready), whose attempts carry no credentials' token or one
meeting `P` (`connTokOk`, the auth plan's C1), or an error. -/
abbrev Client.dialWithContext.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (ctx : GoInterface) (key tep : GoString)
    (cr : GoInterface) (sl : GoSlice) (rb : GoInterface) (eps : List GoString) (atb : GoInterface)
    (P : GoString → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗
      noProxyOptsAt cfg.DialOptions' n ∗
      clientF c go!"authTokenBundle" ↦□ atb ∗ (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗
      ⌜plainEndpoint tep ∧ plainEndpoints eps⌝ ∗
      dialOptsAt sl [.resolvers [rb]] ∗ grpcResolverAt rb etcdScheme eps) }}
    (App (App (App (App (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"dialWithContext"))
      (Val #ctx)) (Val #key)) (Val #tep)) (Val #cr)) (Val #sl))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isEtcdConnG c conn eps ∗ connTokOk conn P ∗ ⌜conn ≠ null⌝) ∨
        ⌜err ≠ GoInterface.nil⌝) }}

end spec

end EtcdGrove
end Perennial
