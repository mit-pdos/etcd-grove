/-
`auth.WithRootInternal` (`server/auth/store.go`), added by etcd#22493 (pr-nocrash/etcd-22493,
2026-11-27): the revocation's inner goroutine calls `auth.WithRootInternal(s.ctx, s.authStore)`
before `LeaseRevoke`, where it called `s.authStore.WithRoot(s.ctx)`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.auth.authStore__WithRoot

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`auth.WithRootInternal(ctx, store)`, auth off**, for the store `*authStore` `st` as an
interface (`auth.authIface st`): with its `tokenProvider` field read-only (the function reads it,
`as.tokenProvider.(*tokenJWT)`, before `IsAuthEnabled`), holding a value (`ifaceNoPanic`: the
assertion's result is bound), and `IsAuthEnabled`'s contract at the caller's
reader resource `RD` with the verdict of the mode `off` (as `authStore.WithRoot.spec`), it returns
`ctx` itself, `RD` back: with the JWT provider `IsAuthEnabled()` answers `false`, and either way
the function falls back to `store.WithRoot(ctx)`, which returns `ctx` with auth off.

The scope is `WithRoot`'s (auth off only: the one caller, the server's expiry revocation, runs with
auth off, `revokeExpiredLeases`' premise): the JWT fast path (`context.WithValue` with the
in-process root identity) and `WithRoot`'s token branch are not proved. -/
abbrev auth.WithRootInternal.spec : Prop :=
  ∀ (st : Loc) (tp : GoInterface) (RD : IProp GF) (ctx : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ RD ∗
      aF go!"tokenProvider" st ↦□ tp ∗ ⌜ifaceNoPanic tp⌝ ∗
      □ ({{ RD }} (App (Val (st @!! go.GoType.PointerType authStore.ty @!! go!"IsAuthEnabled"))
          (Val #()))
        {{ (b : Bool), RET #b; RD ∗ enabledVerdict .off b }}) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.WithRootInternal)) (Val #ctx))
      (Val #(authIface st)))
  {{ RET #ctx; RD }}

end spec

end EtcdGrove
end Perennial
