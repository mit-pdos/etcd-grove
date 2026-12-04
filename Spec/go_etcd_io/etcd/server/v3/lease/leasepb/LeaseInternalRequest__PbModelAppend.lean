/-
`(*leasepb.LeaseInternalRequest).PbModelAppend(b, cached)` (#37 S4.3 batch F, by the S4.1 recipe): appends `leaseIntReqEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + leaseIntReqSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.lease EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file ttlReq. -/
abbrev LeaseInternalRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (ph : Loc) (us : GoSlice) (c : LeaseIntReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + leaseIntReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[leasepb.LeaseInternalRequest, go!"LeaseTimeToLiveRequest"] ↦{dq} ph ∗
      optTtlReq ph c.ttlReq ∗ (if cached then leaseIntReqSubFresh ph c else True) ∗
      l.[leasepb.LeaseInternalRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType leasepb.LeaseInternalRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[leasepb.LeaseInternalRequest, go!"LeaseTimeToLiveRequest"] ↦{dq} ph ∗
      l.[leasepb.LeaseInternalRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ leaseIntReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
