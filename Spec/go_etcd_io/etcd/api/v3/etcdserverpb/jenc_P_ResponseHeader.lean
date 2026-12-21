/-
`jenc_P_ResponseHeader(b, p, d)` (jsongen's encoder of a `*ResponseHeader`; `json_model_gen.go`; #85,
2026-12-04), at a non-nil `p` and a small depth: `jencA_ResponseHeader`'s bytes (`hkvHdrJson h`), no error.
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
abbrev etcdserverpb.jenc_P_ResponseHeader.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (p : Loc) (dq : DFrac) (h : etcdserverpb.ResponseHeader) (d : w64),
  uint.Z d < 999 →
  {{ (b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ p ↦{dq} h : IProp GF) }}
    (App (App (App (Val (@! etcdserverpb.jenc_P_ResponseHeader)) (Val #b)) (Val #p)) (Val #d))
  {{ (b' : GoSlice), RET (PairV #b' #GoInterface.nil);
      b' ↦* (bs ++ hkvHdrJson h) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ p ↦{dq} h }}

end spec

end EtcdGrove
end Perennial
