/-
`srv.GetClient(service, domain, serviceName)` (`client/pkg/srv/srv.go:101`; etcdctl, the gateway and the grpc proxy), over an
arbitrary DNS: the records of the `https` and the `http` service, in this order, and the URL of each (`srv.clientURL`);
an error only if both lookups fail, so a nil error with the records of one service only is possible. The caller owns the
result. (discovery, 2026-12-28) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Defs
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.srv.Assumptions]

/-- See the file header. -/
abbrev srv.GetClient.spec : Prop :=
  ∀ (service domain serviceName : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.srv }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.srv.GetClient)) (Val #service)) (Val #domain)) (Val #serviceName))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ (esl ssl : GoSlice) (ls : List Loc) (hs ps : List _root_.Perennial.net.SRV),
          c ↦ ({ Endpoints' := esl, SRVs' := ssl } : go_etcd_io.etcd.client.pkg.v3.srv.SRVClients) ∗
          esl ↦* (hs.map (fun r => _root_.Perennial.net.url.urlStringF (srv.clientURL go!"https" r)) ++
            ps.map (fun r => _root_.Perennial.net.url.urlStringF (srv.clientURL go!"http" r))) ∗
          ssl ↦* ls ∗ ([∗list] l;r ∈ ls;hs ++ ps, l ↦ r) ∗
          ⌜∀ r ∈ hs ++ ps, _root_.Perennial.net.domainName r.Target'⌝) ∨
        (⌜c = null⌝ ∗ ∃ ii, ⌜err = GoInterface.ok ii⌝ ∗ errOk ii) }}

end spec

end EtcdGrove
end Perennial
