/-
`c.dialWithBalancer(dopts...)` (`client/v3/client.go`; item 5; translated with its body since G-dial,
2026-11-26). Lean-first (no Rocq counterpart).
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

/-- `c.dialWithBalancer()` on a client `New` builds (`retryClientOk`; its configuration `cfg` with
no dial options of the caller's but `n` of `WithNoProxy()`'s, `noProxyOptsAt`; its token bundle, if any, read-only, with
its tokens `""` or meeting `P` (`tokenBundleInv`); its credentials, read-only, nil or grpc's insecure ones (since 2026-12-02, `notes/axiom-review/grpc-creds-peer.md`);
its endpoints `eps`, read-only, plain, at least one (D27); its resolver, not dialed, with them):
an etcd connection to the servers at `eps` (`isEtcdConnG`: its interceptor's contract once the client
is ready), whose attempts carry no credentials' token or one meeting `P` (`connTokOk`), or an
error, `dial`'s: not without a token bundle at endpoints that `url.Parse` takes. -/
abbrev Client.dialWithBalancer.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (cr : GoInterface) (r : Loc)
    (esl : GoSlice) (eps : List GoString) (atb : GoInterface)
    (P : GoString → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗
      noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n eps ∗
      clientF c go!"authTokenBundle" ↦□ atb ∗ (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗ clientF c go!"creds" ↦□ cr ∗
      clientF c go!"endpoints" ↦□ esl ∗ esl ↦*□ eps ∗ ⌜plainEndpoints eps⌝ ∗
      clientF c go!"resolver" ↦□ r ∗ etcdResolverOwn r eps ∗
      ⌜cr = GoInterface.nil ∨ insecureCredsIs cr⌝) }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"dialWithBalancer")) (Val #slice.nil))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isEtcdConnG c conn eps ∗ connTokOk conn P) ∨
        ⌜err ≠ GoInterface.nil ∧
          ¬ (atb = GoInterface.nil ∧ ∀ e ∈ eps, ∀ b ∈ e, passthroughByteOk b)⌝) }}

end spec

end EtcdGrove
end Perennial
