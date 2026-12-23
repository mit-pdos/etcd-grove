/-
`(*etcdserverpb.PutRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.1), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `PutRequest` holding exactly `c` (`putReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`putReqSize`, the length of `putReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`putReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `putReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `PutRequest` holding `c` with the cache `sc` (`putReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbPutRequest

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
abbrev PutRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : PutReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putReqRoC (GF := GF) l c ∗
      (if fr then putReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → putReqSize c < 2 ^ 63 →
        sint.Z n = putReqSize c⌝ ∗
      (⌜cached = false ∧ putReqSize c < 2 ^ 63⌝ -∗ putReqFresh l c) }}

/-- See the file header. -/
abbrev PutRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : PutReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (putReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ putReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, putReqOwnAt l c sc' ∗
      ⌜putReqSize c < 2 ^ 63 → sint.Z n = putReqSize c ∧ sc' = cacheStore (putReqSize c)⌝ }}

/-- **On a put request whose hidden cells are in protobuf's invariant** (`txn.putRequestIs`'s; `proto.Size`'s
call, the axiom's retirement, 2026-12-23): its visible fields read-only at `c`'s, its unknown fields read-only.
Unlike `PbModelSize.spec` it does not ask that the unknown fields be well formed, which `txn.putRequestIs` does
not say and the uncached call does not need. -/
abbrev PutRequest.PbModelSize.specShared : Prop :=
  ∀ (l : Loc) (c : PutReqC) (γ : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ⌜l ≠ null⌝ ∗ putReqCells (GF := GF) l c ∗
      (∃ us : GoSlice, l.[etcdserverpb.PutRequest, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf) ∗
      pbCacheInv etcdserverpb.PutRequest l c.uf γ }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.PutRequest.ty @!! go!"PbModelSize"))
      (Val #false))
  {{ (n : w64), RET #n; ⌜putReqSize c < 2 ^ 63 → sint.Z n = putReqSize c⌝ }}

end spec

end EtcdGrove
end Perennial
