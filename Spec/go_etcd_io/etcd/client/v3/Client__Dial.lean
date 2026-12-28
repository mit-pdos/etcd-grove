/- A separate connection to one member of the Maintenance workload. -/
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

/-- RunMaint constructs a singleton client for each endpoint. Client.Dial
still allocates a fresh resolver and dials a separate connection. No
ownership of the client's shared resolver is required. -/
abbrev Client.Dial.spec : Prop :=
  ∀ (c : Loc) (cfg : go_etcd_io.etcd.client.v3.Config) (cr : GoInterface)
    (esl : GoSlice) (ep : GoString) (atb : GoInterface)
    (P : GoString → IProp GF) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (retryClientOk c ∗ clientF c go!"cfg" ↦□ cfg ∗
      noProxyOptsAt cfg.DialOptions' n ∗ clientDirect n [ep] ∗
      clientF c go!"authTokenBundle" ↦□ atb ∗ (⌜atb = GoInterface.nil⌝ ∨ tokenBundleInv atb P) ∗ clientF c go!"creds" ↦□ cr ∗
      clientF c go!"endpoints" ↦□ esl ∗ esl ↦*□ [ep] ∗ ⌜plainEndpoint ep⌝ ∗
      ⌜cr = GoInterface.nil ∨ insecureCredsIs cr⌝) }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!! go!"Dial")) (Val #ep))
  {{ (conn : Loc) (err : GoInterface), RET (PairV #conn #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ isEtcdConnG c conn [ep] ∗ connTokOk conn P) ∨
        ⌜err ≠ GoInterface.nil ∧
          ¬ (atb = GoInterface.nil ∧ ∀ e ∈ [ep], ∀ b ∈ e, passthroughByteOk b)⌝) }}

end spec

end EtcdGrove
end Perennial
