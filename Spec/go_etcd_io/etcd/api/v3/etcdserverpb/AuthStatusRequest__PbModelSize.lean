/-
`(*etcdserverpb.AuthStatusRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch D, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `AuthStatusRequest` holding exactly `c` (`authStatusReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`authStatusReqSize`, the length of `authStatusReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`authStatusReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `authStatusReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `AuthStatusRequest` holding `c` with the cache `sc` (`authStatusReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthStatusRequest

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
abbrev AuthStatusRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthStatusReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authStatusReqRoC (GF := GF) l c ∗
      (if fr then authStatusReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthStatusRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → authStatusReqSize c < 2 ^ 63 →
        sint.Z n = authStatusReqSize c⌝ ∗
      (⌜cached = false ∧ authStatusReqSize c < 2 ^ 63⌝ -∗ authStatusReqFresh l c) }}

/-- See the file header. -/
abbrev AuthStatusRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthStatusReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (authStatusReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authStatusReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthStatusRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authStatusReqOwnAt l c sc' ∗
      ⌜authStatusReqSize c < 2 ^ 63 → sint.Z n = authStatusReqSize c ∧ sc' = cacheStore (authStatusReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
