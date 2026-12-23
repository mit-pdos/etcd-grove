/-
`(*etcdserverpb.AuthRoleGrantPermissionRequest).PbModelAppend(b, cached)` of a frozen message whose `Name` is
not valid UTF-8 (#91, landing B, 2026-12-23): the invalid-UTF-8 error (`PbAppendErr`), the case
`AuthRoleGrantPermissionRequest.PbModelAppend.spec` excludes by its premise. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGrantPermissionRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev AuthRoleGrantPermissionRequest.PbModelAppend.specErr : Prop :=
  PbAppendErr (GF := GF) etcdserverpb.AuthRoleGrantPermissionRequest.ty authRoleGrantPermissionReqRoC authRoleGrantPermissionReqFresh authRoleGrantPermissionReqSize
    (fun c => ¬ authRoleGrantPermissionReqStrOk c)

end spec

end EtcdGrove
end Perennial
