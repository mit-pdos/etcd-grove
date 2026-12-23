/-
`(*etcdserverpb.InternalRaftRequest).PbModelAppend(b, cached)` of a frozen request that holds, at any level, a string that is not
valid UTF-8 (`irrRefused`; #91, landing B, 2026-12-23): the invalid-UTF-8 error (`PbAppendErr`). Whatever the nesting of its
transaction: `Marshal` checks none. Lean-first.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMarshalErrOk
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalRaftRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.IrrRefused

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
abbrev InternalRaftRequest.PbModelAppend.specErr : Prop :=
  PbAppendErr (GF := GF) etcdserverpb.InternalRaftRequest.ty irrRoC irrFresh irrSize irrRefused

end spec

end EtcdGrove
end Perennial
