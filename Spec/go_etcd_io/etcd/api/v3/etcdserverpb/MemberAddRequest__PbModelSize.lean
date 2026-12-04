/-
`(*etcdserverpb.MemberAddRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch H, 2026-12-04, `Member`'s files without `ID`, `Name` and `ClientURLs`, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `MemberAddRequest` holding exactly `c` (`memberAddReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`memberAddReqSize`, the length of `memberAddReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`memberAddReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `memberAddReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `MemberAddRequest` holding `c` with the cache `sc` (`memberAddReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberAddRequest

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
abbrev MemberAddRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberAddReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberAddReqRoC (GF := GF) l c ∗
      (if fr then memberAddReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → memberAddReqSize c < 2 ^ 63 →
        sint.Z n = memberAddReqSize c⌝ ∗
      (⌜cached = false ∧ memberAddReqSize c < 2 ^ 63⌝ -∗ memberAddReqFresh l c) }}

/-- See the file header. -/
abbrev MemberAddRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberAddReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (memberAddReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberAddReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberAddRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberAddReqOwnAt l c sc' ∗
      ⌜memberAddReqSize c < 2 ^ 63 → sint.Z n = memberAddReqSize c ∧ sc' = cacheStore (memberAddReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
