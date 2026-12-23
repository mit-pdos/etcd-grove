/-
`(*authpb.User).PbModelSize(cached)` (#91 landing B2, 2026-12-23): the size, with its sub-message's
`PbModelSize(cached)`.

- `spec`, on a frozen `User`: the size, and the message fresh for good; with `cached`, only of a message fresh
  already (a cached recompute adds the sub-message's cached size).
- `specOwned`, on an owned `User` (`authUserOwnP`, at the caller's references): uncached, or cached with the
  cache already `cacheStore` of the size and the sub-message fresh; the message then fresh.

`specOwned` for a size below `2^63`, which every caller has (`proto.Marshal`'s is below `2^48`); `spec` says
nothing of a larger one. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbUser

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
abbrev User.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserRoC (GF := GF) l c ∗
      (if cached then authUserFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜authUserSize c < 2 ^ 63 → sint.Z n = authUserSize c⌝ ∗
      (⌜authUserSize c < 2 ^ 63⌝ -∗ authUserFresh l c) }}

/-- See the file header. -/
abbrev User.PbModelSize.specOwned : Prop :=
  ∀ (l : Loc) (c : AuthUserC) (r : AuthUserRefs) (sc : w32) (cached : Bool),
  authUserSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authUserOwnP (GF := GF) l c r sc ∗
      (if cached then ⌜sc = cacheStore (authUserSize c)⌝ ∗ authUserSubFresh r.options c else True) }}
    (App (Val (l @!! go.GoType.PointerType authpb.User.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜sint.Z n = authUserSize c⌝ ∗ authUserOwnPFresh l c r }}

end spec

end EtcdGrove
end Perennial
