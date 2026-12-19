/-
`jencA_HashKVResponse(b, p, d)` (jsongen's encoder of the `HashKVResponse` at `p`, its exported fields
read in place; `json_model_gen.go`; #85, 2026-12-04), its `Header` non-nil, at a small depth: `b` with
the response's JSON after it (`hkvRespJsonV v h`; #99, 2026-12-19: until then some bytes), no error; the response and its header given back.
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
abbrev etcdserverpb.jencA_HashKVResponse.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (p : Loc) (dq : DFrac) (v : etcdserverpb.HashKVResponse)
    (qh : DFrac) (h : etcdserverpb.ResponseHeader) (d : w64),
  uint.Z d < 998 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ p ↦{dq} v ∗ v.Header' ↦{qh} h : IProp GF) }}
    (App (App (App (Val (@! etcdserverpb.jencA_HashKVResponse)) (Val #b)) (Val #p)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ hkvRespJsonV v h) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ p ↦{dq} v ∗ v.Header' ↦{qh} h }}

end spec

end EtcdGrove
end Perennial
