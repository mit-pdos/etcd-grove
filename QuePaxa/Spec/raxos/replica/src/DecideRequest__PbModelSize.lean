/-
`(*raxos.replica.src.DecideRequest).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `DecideRequest` holding exactly `c` (`qpDecReqRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpDecReqSize`, the length of `qpDecReqEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpDecReqFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpDecReqFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `DecideRequest` holding `c` with the cache `sc` (`qpDecReqOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI EtcdPb QpxPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev QpxDecideRequest.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpDecReqC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecReqRoC (GF := GF) l c ∗
      (if fr then qpDecReqFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpDecReqSize c < 2 ^ 63 →
        sint.Z n = qpDecReqSize c⌝ ∗
      (⌜cached = false ∧ qpDecReqSize c < 2 ^ 63⌝ -∗ qpDecReqFresh l c) }}

/-- See the file header. -/
abbrev QpxDecideRequest.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpDecReqC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpDecReqSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDecReqOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideRequest.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpDecReqOwnAt l c sc' ∗
      ⌜qpDecReqSize c < 2 ^ 63 → sint.Z n = qpDecReqSize c ∧ sc' = cacheStore (qpDecReqSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
