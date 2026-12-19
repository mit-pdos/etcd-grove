/-
`(*HashKVRequest).JSONModelMarshalPtr(v)` at `v` a non-nil `*HashKVRequest` (the encoding/json model's per-type
route; jsongen's same-package method; #99, helper "http", 2026-12-19): fresh bytes, the request's JSON
(`hkvReqJson`), no error; the request given back.
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Net.Proof.models_lab.jsoncodec.Quote
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- See the file header. -/
abbrev etcdserverpb.HashKVRequest.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (q : DFrac) (v : etcdserverpb.HashKVRequest),
  {{ (l ↦{q} v : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType etcdserverpb.HashKVRequest.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVRequest.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* hkvReqJson v.Revision' ∗ ownSliceCap w8 s (DFrac.own 1) ∗ l ↦{q} v }}

end spec

end EtcdGrove
end Perennial
