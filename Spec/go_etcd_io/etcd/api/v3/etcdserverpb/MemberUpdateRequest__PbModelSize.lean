/-
`(*etcdserverpb.MemberUpdateRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch H, 2026-12-04, QuePaxa's `Decisions_DecidedSlot`'s files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `MemberUpdateRequest` holding exactly `c` (`memberUpdReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`memberUpdReqSize`, the length of `memberUpdReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`memberUpdReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `memberUpdReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `MemberUpdateRequest` holding `c` with the cache `sc` (`memberUpdReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMemberUpdateRequest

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
abbrev MemberUpdateRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberUpdReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberUpdReqRoC (GF := GF) l c ∗
      (if fr then memberUpdReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → memberUpdReqSize c < 2 ^ 63 →
        sint.Z n = memberUpdReqSize c⌝ ∗
      (⌜cached = false ∧ memberUpdReqSize c < 2 ^ 63⌝ -∗ memberUpdReqFresh l c) }}

/-- See the file header. -/
abbrev MemberUpdateRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberUpdReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (memberUpdReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberUpdReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MemberUpdateRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberUpdReqOwnAt l c sc' ∗
      ⌜memberUpdReqSize c < 2 ^ 63 → sint.Z n = memberUpdReqSize c ∧ sc' = cacheStore (memberUpdReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
