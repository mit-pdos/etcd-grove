/-
`(*etcdserverpb.AuthRoleGetRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `AuthRoleGetRequest` holding exactly `c` (`authRoleGetReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`authRoleGetReqSize`, the length of `authRoleGetReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`authRoleGetReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `authRoleGetReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `AuthRoleGetRequest` holding `c` with the cache `sc` (`authRoleGetReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthRoleGetRequest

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
abbrev AuthRoleGetRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleGetReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGetReqRoC (GF := GF) l c ∗
      (if fr then authRoleGetReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGetRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → authRoleGetReqSize c < 2 ^ 63 →
        sint.Z n = authRoleGetReqSize c⌝ ∗
      (⌜cached = false ∧ authRoleGetReqSize c < 2 ^ 63⌝ -∗ authRoleGetReqFresh l c) }}

/-- See the file header. -/
abbrev AuthRoleGetRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthRoleGetReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (authRoleGetReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleGetReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthRoleGetRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleGetReqOwnAt l c sc' ∗
      ⌜authRoleGetReqSize c < 2 ^ 63 → sint.Z n = authRoleGetReqSize c ∧ sc' = cacheStore (authRoleGetReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
