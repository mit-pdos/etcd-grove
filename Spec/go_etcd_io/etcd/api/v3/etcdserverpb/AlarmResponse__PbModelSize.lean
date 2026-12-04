/-
`(*etcdserverpb.AlarmResponse).PbModelSize(cached)` (#37 S4.3 batch I, `LeaseLeasesResponse`'s with `AlarmMember` elements): the size, from its sub-messages'
`PbModelSize(cached)` (`PbAlarmResponse.lean`'s header).

- `spec`, on a frozen `AlarmResponse` (`alarmRespRoC`): uncached, the size, and the message fresh for good
  (`alarmRespFresh`: its own flag and its sub-messages'); cached, **only under the witness** (`cached = true →
  fr = true`: a cached recompute adds the sub-messages' cached sizes, so without their witnesses it could
  store a stale-derived size into a flagged cache).
- `specOwned`, on an owned `AlarmResponse` (`alarmRespOwnP`, frozen sub-messages): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-messages fresh, the size; the cache then `cacheStore`
  of it and the sub-messages fresh.
Lean-first.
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
abbrev AlarmResponse.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AlarmRespC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ alarmRespRoC (GF := GF) l c ∗
      (if fr then alarmRespFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜alarmRespSize c < 2 ^ 63 → sint.Z n = alarmRespSize c⌝ ∗
      (⌜cached = false ∧ alarmRespSize c < 2 ^ 63⌝ -∗ alarmRespFresh l c) }}

/-- See the file header. -/
abbrev AlarmResponse.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AlarmRespC) (sc : w32) (ph : Loc) (ss : GoSlice) (ps : List Loc)
    (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ alarmRespOwnP (GF := GF) l c sc ph ss ps ∗
      (if cached then ⌜sc = cacheStore (alarmRespSize c)⌝ ∗ alarmRespSubFresh ph ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmResponse.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, alarmRespOwnP l c sc' ph ss ps ∗
      ⌜alarmRespSize c < 2 ^ 63 → sint.Z n = alarmRespSize c ∧ sc' = cacheStore (alarmRespSize c)⌝ ∗
      (⌜alarmRespSize c < 2 ^ 63⌝ -∗ alarmRespSubFresh ph ps c) }}

end spec

end EtcdGrove
end Perennial
