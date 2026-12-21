/-
`json.Marshal` of a `*etcdserverpb.HashKVRequest` (boxed in `any`): `HashByRev`'s `json.Marshal(hashReq)`
(`server/etcdserver/corrupt.go:581`; #99, helper "http", 2026-12-19). No error; fresh bytes, the request's JSON
(`hkvReqJson`; the encoding/json model's dispatch to the generated `JSONModelMarshalPtr`), the request read at
any fraction and given back. Lean-first.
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
abbrev encoding.json.MarshalHashKVRequestPtr.spec : Prop :=
  ∀ (l : Loc) (q : DFrac) (v : go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ l ↦{q} v }}
    (App (Val (@! _root_.Perennial.encoding.json.Marshal))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.HashKVRequest.ty) #l)))
  {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil); l ↦{q} v ∗ sl ↦* hkvReqJson v.Revision' }}

end spec

end EtcdGrove
end Perennial
