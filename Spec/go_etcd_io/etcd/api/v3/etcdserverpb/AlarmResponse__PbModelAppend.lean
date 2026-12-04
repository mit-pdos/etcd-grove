/-
`(*etcdserverpb.AlarmResponse).PbModelAppend(b, cached)` (#37 S4.3 batch I, `LeaseLeasesResponse`'s with `AlarmMember` elements): appends `alarmRespEnc c` and returns
`nil`: each present sub-message's tag, its size (its `PbModelSize(cached)`, under its witness when cached)
and its encoding (its `PbModelAppend`), whose length is that size (so the size check passes). Over the
level's fields at any fraction and its frozen sub-messages, so that it serves a frozen and an owned
message alike. The result must fit an `int` (`bs.length + alarmRespSize c < 2^48`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse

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
abbrev AlarmResponse.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (dq ds du : DFrac) (ph : Loc) (ss : GoSlice) (ps : List Loc) (us : GoSlice) (c : AlarmRespC)
    (b : GoSlice) (bs : List w8) (cached : Bool),
  l ≠ null → bs.length + alarmRespSize c < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗
      l.[etcdserverpb.AlarmResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      optHdr ph c.header ∗ ([∗list] p;k ∈ ps;c.alarms, alarmMemRoC p k) ∗
      (if cached then alarmRespSubFresh ph ps c else True) ∗
      l.[etcdserverpb.AlarmResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelAppend"))
      (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      l.[etcdserverpb.AlarmResponse, go!"Header"] ↦{dq} ph ∗
      l.[etcdserverpb.AlarmResponse, go!"Alarms"] ↦{dq} ss ∗ ss ↦*{ds} ps ∗
      l.[etcdserverpb.AlarmResponse, go!"unknownFields"] ↦{dq} us ∗ us ↦*{du} c.uf ∗
      b' ↦* (bs ++ alarmRespEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
