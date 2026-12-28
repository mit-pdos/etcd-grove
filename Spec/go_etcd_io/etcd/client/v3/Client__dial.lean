/-
`c.dial(creds, dopts...)` (`client/v3/client.go`; item 5): the dial. Lean-first (no Rocq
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

/-- `c.dial(creds, dopts...)` on a client `New` builds (`retryClientOk`; its configuration
`cfg` with no dial options of the caller's but `n` of `WithNoProxy()`'s, `noProxyOptsAt`, appended last; its token bundle, if any, read-only, with
its tokens `""` or meeting `P` (`tokenBundleInv`); its endpoints
`eps`, read-only, plain, at least one, D27), with the one option `WithResolvers(rb)` of a resolver of
etcd's scheme to `eps` (taken): an etcd connection to the servers at `eps` (`isEtcdConnG`: the retry interceptor installed,
its contract once the client is ready), whose attempts carry no credentials' token or one meeting
`P` (`connTokOk`, the auth plan's C1), or an error. The client's credentials `creds` are nil (etcd's
plain client; it dials with no proxy, `clientDirect`, #102, 2026-12-25) or grpc's insecure ones (since 2026-12-02: grpc's `NewClient` dials only with insecure
transport credentials, `notes/axiom-review/grpc-creds-peer.md`). -/
abbrev Client.dial.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (cr : GoInterface) (sl : GoSlice)
    (rb : GoInterface) (esl : GoSlice) (eps : List GoString) (atb : GoInterface)
    (P : GoString → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗
      noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n eps ∗
      clientF c go!"authTokenBundle" ↦□ atb ∗ (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗
      clientF c go!"endpoints" ↦□ esl ∗ esl ↦*□ eps ∗ ⌜plainEndpoints eps⌝ ∗
      dialOptsAt sl [.resolvers [rb]] ∗ grpcResolverAt rb etcdScheme eps ∗
      ⌜cr = GoInterface.nil ∨ insecureCredsIs cr⌝) }}
    (App (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"dial")) (Val #cr)) (Val #sl))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isEtcdConnG c conn eps ∗ connTokOk conn P) ∨
        ⌜err ≠ GoInterface.nil ∧
          ¬ (atb = GoInterface.nil ∧ ∀ e ∈ eps, ∀ b ∈ e, passthroughByteOk b)⌝) }}

end spec

end EtcdGrove
end Perennial
