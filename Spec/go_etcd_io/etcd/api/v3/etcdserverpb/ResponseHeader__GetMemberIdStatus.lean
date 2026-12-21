module

public import Proof.go_etcd_io.etcd.cache.v3.Base

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI etcd_dist EtcdPb go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- Reading an optional Status header. The generated getter returns zero
when protobuf decoding left the header absent. -/
abbrev ResponseHeader.GetMemberId.statusSpec : Prop :=
  ∀ (h : Loc) (m : Option HdrC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ statusMemberAt h m }}
    (App (Val (h @!! go.GoType.PointerType etcdserverpb.ResponseHeader.ty @!! go!"GetMemberId")) (Val #()))
  {{ RET #((m.map HdrC.memberId).getD (W64 0)); True }}

end spec

end EtcdGrove
end Perennial
