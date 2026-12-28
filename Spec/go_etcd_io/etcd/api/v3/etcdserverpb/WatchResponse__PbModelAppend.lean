/-
`(*etcdserverpb.WatchResponse).PbModelAppend(b, cached)` (#37 S4.3 batch G, by the S4.1 recipe): appends
`watchRespEnc c` and returns `nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its
witness when cached) and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes),
the events last, one record each. Over the level's fields at any fraction and its frozen sub-messages, so that it
serves a frozen and an owned message alike. The result must fit an `int` (`bs.length + watchRespSize c < 2^48`),
and the message must marshal (its `CancelReason` valid UTF-8: else the method appends it and returns an error,
`ValidString`). Lean-first.

`specFail` (#37, `PbMarshalFailOk`, 2026-12-05): the same call at any content: the method returns `nil`
only if `CancelReason` is valid UTF-8 (the fields and the buffer come back, and `b`'s array: `sliceKeep`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbWatchResponse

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
abbrev WatchResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : WatchRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → models_lab.pbcodec.utf8Valid c.cancelReason = true → bs.length + watchRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optHdr ph c.header ∗ ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗
      (if cached then watchRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ watchRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

/-- See the file header (`specFail`). -/
abbrev WatchResponse.PbModelAppend.specFail : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : WatchRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + watchRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optHdr ph c.header ∗ ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗
      (if cached then watchRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (∃ (bs' : List w8), b' ↦* bs' ∗ ownSliceCap w8 b' (DFrac.own 1)) ∗ sliceKeep w8 b b' ∗
      ⌜err = GoInterface.nil → models_lab.pbcodec.utf8Valid c.cancelReason = true⌝ }}

/-- **What `PbModelAppend` writes when it succeeds, at every size** (`PbExactSeqOk`'s append clause; the sub-messages'
witnesses, guarded by their sizes, as the size calls inside need them). -/
abbrev WatchResponse.PbModelAppend.specExact : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : WatchRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optHdr ph c.header ∗ ([∗list] p;e ∈ ps;c.events, eventRoC p e) ∗
      (if cached then watchRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.WatchResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      l.[etcdserverpb.WatchResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.WatchResponse, go!"WatchId"] ↦{dq} c.watchId ∗
      l.[etcdserverpb.WatchResponse, go!"Created"] ↦{dq} c.created ∗
      l.[etcdserverpb.WatchResponse, go!"Canceled"] ↦{dq} c.canceled ∗
      l.[etcdserverpb.WatchResponse, go!"CompactRevision"] ↦{dq} c.compactRevision ∗
      l.[etcdserverpb.WatchResponse, go!"CancelReason"] ↦{dq} c.cancelReason ∗
      l.[etcdserverpb.WatchResponse, go!"Fragment"] ↦{dq} c.fragment ∗
      l.[etcdserverpb.WatchResponse, go!"Events"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.WatchResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      (⌜err = GoInterface.nil⌝ -∗ b' ↦* (bs ++ watchRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1)) }}

end spec

end EtcdGrove
end Perennial
