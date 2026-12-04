/-
`(*etcdserverpb.MemberListRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `MemberListRequest` holding exactly `c` (`memberListReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`memberListReqSize`, the length of `memberListReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`memberListReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `memberListReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `MemberListRequest` holding `c` with the cache `sc` (`memberListReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberListRequest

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
abbrev MemberListRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberListReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberListReqRoC (GF := GF) l c ∗
      (if fr then memberListReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberListRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → memberListReqSize c < 2 ^ 63 →
        sint.Z n = memberListReqSize c⌝ ∗
      (⌜cached = false ∧ memberListReqSize c < 2 ^ 63⌝ -∗ memberListReqFresh l c) }}

/-- See the file header. -/
abbrev MemberListRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberListReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (memberListReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberListReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberListRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberListReqOwnAt l c sc' ∗
      ⌜memberListReqSize c < 2 ^ 63 → sint.Z n = memberListReqSize c ∧ sc' = cacheStore (memberListReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
