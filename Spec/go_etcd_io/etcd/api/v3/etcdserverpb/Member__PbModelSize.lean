/-
`(*etcdserverpb.Member).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch H, 2026-12-04, `MemberUpdateRequest`'s files with `Name`, `ClientURLs` and `IsLearner` added, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `Member` holding exactly `c` (`memberRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`memberSize`, the length of `memberEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`memberFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `memberFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `Member` holding `c` with the cache `sc` (`memberOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember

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
abbrev Member.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : MemberC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberRoC (GF := GF) l c ∗
      (if fr then memberFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → memberSize c < 2 ^ 63 →
        sint.Z n = memberSize c⌝ ∗
      (⌜cached = false ∧ memberSize c < 2 ^ 63⌝ -∗ memberFresh l c) }}

/-- See the file header. -/
abbrev Member.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : MemberC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (memberSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ memberOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.Member.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, memberOwnAt l c sc' ∗
      ⌜memberSize c < 2 ^ 63 → sint.Z n = memberSize c ∧ sc' = cacheStore (memberSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
