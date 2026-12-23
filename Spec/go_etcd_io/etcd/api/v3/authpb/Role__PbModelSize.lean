/-
`(*authpb.Role).PbModelSize(cached)` (#91 landing B2, by #37's S4.1 recipe), on an owned `Role` (`authRoleOwnP`, its permissions
frozen): the size, from its permissions' `PbModelSize(cached)`; uncached, or cached with the cache already
`cacheStore` of the size and the permissions fresh. The cache is then `cacheStore` of it and the permissions
fresh; the message's slices are the ones it had. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.authpb.PbRole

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
abbrev Role.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : AuthRoleC) (sc : w32) (nm ss us : GoSlice) (ps : List Loc) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ authRoleOwnP (GF := GF) l c sc nm ss us ps ∗
      (if cached then ⌜sc = cacheStore (authRoleSize c)⌝ ∗ authRoleSubFresh ps c else True) }}
    (App (Val (l @!! go.GoType.PointerType authpb.Role.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ∃ sc' : w32, authRoleOwnP l c sc' nm ss us ps ∗
      ⌜authRoleSize c < 2 ^ 63 → sint.Z n = authRoleSize c ∧ sc' = cacheStore (authRoleSize c)⌝ ∗
      (⌜authRoleSize c < 2 ^ 63⌝ -∗ authRoleSubFresh ps c) }}

end spec

end EtcdGrove
end Perennial
