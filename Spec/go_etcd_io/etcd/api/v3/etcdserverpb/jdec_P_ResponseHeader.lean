/-
`jdec_P_ResponseHeader(b, i, q, e)` (jsongen's decoder of a `*ResponseHeader`, etcdserverpb's
`json_model_gen.go`), any bytes where its helpers' specs hold (`etcdserverpb.rhPDec bs i hdr err = some
((hdr', err'), k)`): the pointer `*q`, holding `hdr` (`etcdserverpb.hdrOwn`: nil for `none`), ends holding
`hdr'` (`null` sets it nil; else the header, a fresh one if it was nil, decoded), the error slot from `err`
to `err'`, `k` the index after the value. `isPkgInit strings` (`FoldEq`'s). #99 helper "http", 2026-12-19.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKVResp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev etcdserverpb.jdec_P_ResponseHeader.spec : Prop :=
  ∀ (b : GoSlice) (dq : DFrac) (bs : List w8) (i : w64) (q hp e : Loc)
    (hdr hdr' : Option etcdserverpb.ResponseHeader) (err err' : Bool) (k : Nat),
  etcdserverpb.rhPDec bs (uint.nat i) hdr err = some ((hdr', err'), k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ b ↦*{dq} bs ∗ q ↦ hp ∗
      etcdserverpb.hdrOwn hp hdr ∗ etcdserverpb.errOwn e err : IProp GF) }}
    (App (App (App (App (Val (@! etcdserverpb.jdec_P_ResponseHeader)) (Val #b)) (Val #i)) (Val #q))
      (Val #e))
  {{ RET #(W64 (k : Int)); b ↦*{dq} bs ∗
      ∃ hp' : Loc, q ↦ hp' ∗ etcdserverpb.hdrOwn hp' hdr' ∗ etcdserverpb.errOwn e err' }}

end spec

end EtcdGrove
end Perennial
