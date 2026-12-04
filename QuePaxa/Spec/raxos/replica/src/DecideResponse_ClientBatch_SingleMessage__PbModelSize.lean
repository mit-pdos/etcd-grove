/-
`(*raxos.replica.src.DecideResponse_ClientBatch_SingleMessage).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4 QuePaxa, 2026-12-04, etcdserverpb.AuthRoleAddRequest's files renamed, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `DecideResponse_ClientBatch_SingleMessage` holding exactly `c` (`qpDrSingleRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`qpDrSingleSize`, the length of `qpDrSingleEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`qpDrSingleFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `qpDrSingleFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `DecideResponse_ClientBatch_SingleMessage` holding `c` with the cache `sc` (`qpDrSingleOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import QuePaxa.Proof.raxos.replica.src.PbDecideResponse_ClientBatch_SingleMessage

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
abbrev QpxDecideResponse_ClientBatch_SingleMessage.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : QpDrSingleC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDrSingleRoC (GF := GF) l c ∗
      (if fr then qpDrSingleFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → qpDrSingleSize c < 2 ^ 63 →
        sint.Z n = qpDrSingleSize c⌝ ∗
      (⌜cached = false ∧ qpDrSingleSize c < 2 ^ 63⌝ -∗ qpDrSingleFresh l c) }}

/-- See the file header. -/
abbrev QpxDecideResponse_ClientBatch_SingleMessage.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : QpDrSingleC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (qpDrSingleSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ qpDrSingleOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType raxos.replica.src.DecideResponse_ClientBatch_SingleMessage.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, qpDrSingleOwnAt l c sc' ∗
      ⌜qpDrSingleSize c < 2 ^ 63 → sint.Z n = qpDrSingleSize c ∧ sc' = cacheStore (qpDrSingleSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
