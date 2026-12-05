/-
`(*etcdserverpb.AuthUserListRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `AuthUserListRequest` holding exactly `c` (`authUserListReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`authUserListReqSize`, the length of `authUserListReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`authUserListReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `authUserListReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `AuthUserListRequest` holding `c` with the cache `sc` (`authUserListReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserListRequest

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
abbrev AuthUserListRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserListReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserListReqRoC (GF := GF) l c ∗
      (if fr then authUserListReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserListRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → authUserListReqSize c < 2 ^ 63 →
        sint.Z n = authUserListReqSize c⌝ ∗
      (⌜cached = false ∧ authUserListReqSize c < 2 ^ 63⌝ -∗ authUserListReqFresh l c) }}

/-- See the file header. -/
abbrev AuthUserListRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserListReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (authUserListReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserListReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserListRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authUserListReqOwnAt l c sc' ∗
      ⌜authUserListReqSize c < 2 ^ 63 → sint.Z n = authUserListReqSize c ∧ sc' = cacheStore (authUserListReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
