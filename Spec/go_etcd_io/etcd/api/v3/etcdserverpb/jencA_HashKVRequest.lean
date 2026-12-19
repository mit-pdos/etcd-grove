/-
`jencA_HashKVRequest(b, p, d)` (jsongen's encoder of the `HashKVRequest` at `p`, its exported field read in
place; `json_model_gen.go`; #99, helper "http", 2026-12-19), at a small depth: `b` with the request's JSON after
it (`hkvReqJson v.Revision'`), no error; the request given back.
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
abbrev etcdserverpb.jencA_HashKVRequest.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (p : Loc) (dq : DFrac) (v : etcdserverpb.HashKVRequest) (d : w64),
  uint.Z d < 998 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ p ↦{dq} v : IProp GF) }}
    (App (App (App (Val (@! etcdserverpb.jencA_HashKVRequest)) (Val #b)) (Val #p)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ hkvReqJson v.Revision') ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ p ↦{dq} v }}

end spec

end EtcdGrove
end Perennial
