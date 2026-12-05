/-
`(*authpb.UserAddOptions).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`;
#37 S4.3 batch F, by the S4.1 recipe), as `raftpb.Entry`'s (`spec`) and on an owned message (`specOwned`).

- `spec`, on a frozen `UserAddOptions` holding exactly `c` (`userAddOptsRoC`, the size cache in `pbMsg`'s
  invariant with its flag): uncached, it returns `c`'s size (`userAddOptsSize`, the length of `userAddOptsEnc c`),
  stores the cache (`cacheStore`) atomically and sets the flag, leaving the message fresh for good
  (`userAddOptsFresh`); cached, it returns the cache minus one if above 0, else recomputes, so nothing is
  claimed of its result unless the caller holds `userAddOptsFresh` (`fr`). The size is claimed when it fits
  an `int` (a premise of the post).
- `specOwned`, on an owned `UserAddOptions` holding `c` with the cache `sc` (`userAddOptsOwnAt`): uncached, or
  cached with `sc` already `cacheStore` of the size, it returns the size and leaves the cache
  `cacheStore` of it (when the size fits an `int`).
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUserAddOptions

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
abbrev UserAddOptions.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : UserAddOptsC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ userAddOptsRoC (GF := GF) l c ∗
      (if fr then userAddOptsFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType authpb.UserAddOptions.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → userAddOptsSize c < 2 ^ 63 →
        sint.Z n = userAddOptsSize c⌝ ∗
      (⌜cached = false ∧ userAddOptsSize c < 2 ^ 63⌝ -∗ userAddOptsFresh l c) }}

/-- See the file header. -/
abbrev UserAddOptions.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : UserAddOptsC) (sc : w32) (cached : Bool),
  (cached = true → sc = cacheStore (userAddOptsSize c)) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ userAddOptsOwnAt (GF := GF) l c sc }}
    (App (Val (l @!! go.GoType.PointerType authpb.UserAddOptions.ty @!! go!"PbModelSize"))
      (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, userAddOptsOwnAt l c sc' ∗
      ⌜userAddOptsSize c < 2 ^ 63 → sint.Z n = userAddOptsSize c ∧ sc' = cacheStore (userAddOptsSize c)⌝ }}

end spec

end EtcdGrove
end Perennial
