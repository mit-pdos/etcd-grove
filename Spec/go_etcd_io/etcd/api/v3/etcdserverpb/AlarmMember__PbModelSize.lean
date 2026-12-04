/-
`(*etcdserverpb.AlarmMember).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `AlarmMember` holding exactly `c` (`alarmMemRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`alarmMemSize`, the length of `alarmMemEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`alarmMemFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `alarmMemFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `AlarmMember` holding `c` with the cache `sc` (`alarmMemOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmMember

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
abbrev AlarmMember.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AlarmMemC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ alarmMemRoC (GF := GF) l c ∗
      (if fr then alarmMemFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmMember.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → alarmMemSize c < 2 ^ 63 →
        sint.Z n = alarmMemSize c⌝ ∗
      (⌜cached = false ∧ alarmMemSize c < 2 ^ 63⌝ -∗ alarmMemFresh l c) }}

/-- See the file header. -/
abbrev AlarmMember.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AlarmMemC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (alarmMemSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ alarmMemOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AlarmMember.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, alarmMemOwnAt l c sc' ∗
      ⌜alarmMemSize c < 2 ^ 63 → sint.Z n = alarmMemSize c ∧ sc' = cacheStore (alarmMemSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
