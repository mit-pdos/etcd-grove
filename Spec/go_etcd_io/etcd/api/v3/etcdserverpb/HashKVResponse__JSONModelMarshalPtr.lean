/-
`(*HashKVResponse).JSONModelMarshalPtr(v)` at `v` a non-nil `*HashKVResponse` with a non-nil `Header`
(the encoding/json model's per-type route; jsongen's same-package method; #85, 2026-12-04): fresh
bytes, the response's JSON (`hkvRespJsonV v h`; #99, 2026-12-19), no error; the response and its header given back.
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
abbrev etcdserverpb.HashKVResponse.JSONModelMarshalPtr.spec : Prop :=
  ∀ (jr l : Loc) (q : DFrac) (v : etcdserverpb.HashKVResponse) (qh : DFrac)
    (h : etcdserverpb.ResponseHeader),
  {{ (l ↦{q} v ∗ v.Header' ↦{qh} h : IProp GF) }}
    (App (Val (jr @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"JSONModelMarshalPtr"))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVResponse.ty) #l)))
  {{ (s : GoSlice), RET (PairV #s #GoInterface.nil);
      s ↦* hkvRespJsonV v h ∗ ownSliceCap w8 s (DFrac.own 1) ∗ l ↦{q} v ∗ v.Header' ↦{qh} h }}

end spec

end EtcdGrove
end Perennial
