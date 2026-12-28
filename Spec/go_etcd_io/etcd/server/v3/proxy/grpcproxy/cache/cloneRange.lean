/- Keep the size fact needed by keyFunc after setting Serializable on the clone. -/
module
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI EtcdPb go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

abbrev cache.cloneRange.spec : Prop :=
  ∀ (q : Loc) (r : RangeReqC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ rangeReqRoC q r }}
    (App (Val (@! google_golang_org.protobuf.proto.Clone))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #q)))
  {{ (l' : Loc), RET #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l');
      rangeReqDecC l' r ∗ ⌜rangeReqSize {r with serializable := true} < 2 ^ 48⌝ }}

end Perennial.EtcdGrove.grpcproxy
