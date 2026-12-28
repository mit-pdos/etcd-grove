/-
`(*etcdserverpb.WatchRequest).PbModelAppend(b, cached)` (#37 S4.3 batch G): its encoding appended to `b`
(`watchReqEnc`), its member's record written through the member's `PbModelSize`/`PbModelAppend`; cached, under the
member's witness. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchRequest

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
abbrev WatchRequest.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : WatchReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + watchReqSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗ watchReqURo iv c.req ∗
      (if cached then watchReqUFresh iv c.req else True) ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ watchReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **At every size, whatever the size caches hold** (K-a2's repair, `PbExactOk`): if `nil` comes back, the encoding was
appended. A sub-message's length prefix is compared with what follows it, so a stale or wrapped size is an error. -/
abbrev WatchRequest.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (iv : GoInterface) (us : GoSlice) (c : WatchReqC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗ watchReqURo iv c.req ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchRequest.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.WatchRequest, go!"RequestUnion"] ↦{dq} iv ∗
      l.[etcdserverpb.WatchRequest, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ watchReqEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
