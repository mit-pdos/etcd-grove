/-
`json.Marshal` of a `*etcdserverpb.HashKVResponse`, its bytes stated (#99, helper "http", 2026-12-19): the
response's JSON, `hkvRespJsonV v h` (jsongen's encoder, `jencA_HashKVResponse`); otherwise as
`MarshalHashKVResponsePtr.spec` (which follows from it). The original text of that spec:
`json.Marshal` of a `*etcdserverpb.HashKVResponse` (boxed in `any`) whose `Header` is non-nil:
`hashKVHandler.ServeHTTP`'s `json.Marshal(resp)` (`server/etcdserver/corrupt.go`; #85, 2026-12-04). No
error; fresh bytes (the encoding/json model's dispatch to the generated `JSONModelMarshalPtr`), the
response and its header read at any fraction and given back. Proved in
`Proof/encoding/json/MarshalHashKVResponsePtr.lean`. Lean-first.
-/
module

public import Proof.encoding.json.Base
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonEncHashKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev encoding.json.MarshalHashKVResponsePtr.specBytes : Prop :=
  ∀ (l : Loc) (q : DFrac) (v : go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse) (qh : DFrac)
    (h : go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ l ↦{q} v ∗ v.Header' ↦{qh} h }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.HashKVResponse.ty) #l)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil);
      l ↦{q} v ∗ v.Header' ↦{qh} h ∗ sl ↦* hkvRespJsonV v h }}

end spec

end EtcdGrove
end Perennial
