/-
`(*etcdserverpb.InternalAuthenticateRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 IRR step 1, 2026-12-04, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `InternalAuthenticateRequest` holding exactly `c` (`internalAuthReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`internalAuthReqSize`, the length of `internalAuthReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`internalAuthReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `internalAuthReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `InternalAuthenticateRequest` holding `c` with the cache `sc` (`internalAuthReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbInternalAuthenticateRequest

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
abbrev InternalAuthenticateRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : InternalAuthReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ internalAuthReqRoC (GF := GF) l c ∗
      (if fr then internalAuthReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → internalAuthReqSize c < 2 ^ 63 →
        sint.Z n = internalAuthReqSize c⌝ ∗
      (⌜cached = false ∧ internalAuthReqSize c < 2 ^ 63⌝ -∗ internalAuthReqFresh l c) }}

/-- See the file header. -/
abbrev InternalAuthenticateRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : InternalAuthReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (internalAuthReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ internalAuthReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.InternalAuthenticateRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, internalAuthReqOwnAt l c sc' ∗
      ⌜internalAuthReqSize c < 2 ^ 63 → sint.Z n = internalAuthReqSize c ∧ sc' = cacheStore (internalAuthReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
