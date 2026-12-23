/-
`(*etcdserverpb.InternalAuthenticateRequest).PbModelAppend(b, cached)` of a frozen message one of whose strings (`Name`, `Password`, `SimpleToken`) is
not valid UTF-8 (#91, landing B, 2026-12-23): the invalid-UTF-8 error (`PbAppendErr`), the case
`InternalAuthenticateRequest.PbModelAppend.spec` excludes by its premise. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequest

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
abbrev InternalAuthenticateRequest.PbModelAppend.specErr : Prop :=
  PbAppendErr (GF := GF) etcdserverpb.InternalAuthenticateRequest.ty internalAuthReqRoC internalAuthReqFresh internalAuthReqSize
    (fun c => ¬ internalAuthReqStrOk c)

end spec

end EtcdGrove
end Perennial
