/-
`(*mvccpb.Event).PbModelAppend(b, cached)` (#37 S4.3 batch G): appends `eventEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + eventSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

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
abbrev mvccpb.Event.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pk pp : Loc) (us : GoSlice) (c : EventC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null → bs.length + eventSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[mvccpb.Event, go!"Type"] ↦{dq} c.type ∗
      l.[mvccpb.Event, go!"Kv"] ↦{dq} pk ∗ l.[mvccpb.Event, go!"PrevKv"] ↦{dq} pp ∗
      optKv pk c.kv ∗ optKv pp c.prevKv ∗ (if cached then eventSubFresh pk pp c else True) ∗
      l.[mvccpb.Event, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[mvccpb.Event, go!"Type"] ↦{dq} c.type ∗
      l.[mvccpb.Event, go!"Kv"] ↦{dq} pk ∗ l.[mvccpb.Event, go!"PrevKv"] ↦{dq} pp ∗
      l.[mvccpb.Event, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ eventEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- **What `PbModelAppend` writes when it succeeds, at every size** (for `WatchResponse`'s `specExact`): no witness is
asked, the size check after each sub-message making its length prefix right. -/
abbrev mvccpb.Event.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq du : DFrac) (pk pp : Loc) (us : GoSlice) (c : EventC) (b : GoSlice) (bs : List w8)
    (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[mvccpb.Event, go!"Type"] ↦{dq} c.type ∗
      l.[mvccpb.Event, go!"Kv"] ↦{dq} pk ∗ l.[mvccpb.Event, go!"PrevKv"] ↦{dq} pp ∗
      optKv pk c.kv ∗ optKv pp c.prevKv ∗
      l.[mvccpb.Event, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType mvccpb.Event.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[mvccpb.Event, go!"Type"] ↦{dq} c.type ∗
      l.[mvccpb.Event, go!"Kv"] ↦{dq} pk ∗ l.[mvccpb.Event, go!"PrevKv"] ↦{dq} pp ∗
      l.[mvccpb.Event, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ eventEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
