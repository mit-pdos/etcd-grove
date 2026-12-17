/-
`newTokenProviderSimple(lg, indexWaiter, TokenTTL)` (`server/auth/simple_token.go`): the simple
token provider's constructor, for `NewTokenProvider`. Lean-first (no Rocq counterpart); the auth
plan's E2g (2026-10-25). Until E2g its proof was `tokenSimple_new` (S5e, `TokenKeeperRun.lean`),
which takes a positive TTL and the index waiter's contract; this statement takes neither, so that
`NewTokenProvider`, whose TTL and waiter are its caller's, can call it: the provider's facts are
given for a positive TTL only, and its index waiter as the field's value (`tokenSimple_new`
derives the old statement).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.TokenSimpleAdmin

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.auth

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `newTokenProviderSimple(lg, iw, ttl)`, for a logger nil or a zap logger (`zapLoggerOrNil`;
premise fixes 6: the provider's `enable` logs through it): a provider `p` whose index waiter is `iw` (read-only);
for a positive TTL, under fresh names, the provider's read-only facts (`simpleOk`: its logger, a zap
logger, `zap.NewNop()`'s for a nil `lg`, and its mutex with the lock invariant: no token, no keeper),
the admin side's share (`simpleAdmin`, no keeper) and the authority over the rights to issue tokens
(`γt`, empty). For a TTL not positive the waiter and the admin side's half of the keeper field,
`nil` (no mutex invariant: it records a positive TTL, which the keeper's `run` needs; the half is what
a disabled store's `invalidateUser` reads, `auth.tokenProviderOff`, #89 step 1c, 2026-12-05). -/
abbrev auth.newTokenProviderSimple.spec : Prop :=
  ∀ (lg : Loc) (iw : GoFunc) (ttl : time.Duration),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.newTokenProviderSimple)) (Val #lg))
      (Val #iw)) (Val #ttl))
  {{ (p : Loc), RET #p; auth.tsF go!"indexWaiter" p ↦□ iw ∗
      ((⌜sint.Z ttl ≤ 0⌝ ∗
          auth.tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} (null : Loc)) ∨
        ∃ γt γf : GName, auth.simpleOk p γt γf ∗ auth.simpleAdmin p ∗
        ghostMapAuth γt 1 (∅ : GMap GoString GoString)) }}

/-- **`newTokenProviderSimple` at the caller's token names** (#50 F7 S2, P-A1): `spec` with the issued tokens'
authority `auth.tokAuth γt γf ∅` given (the distributed start's, `authNamesFreshD`) in place of allocated; the
rights' authority `γf` stays the caller's, so the post does not return it. -/
abbrev auth.newTokenProviderSimple.specAt : Prop :=
  ∀ (lg : Loc) (iw : GoFunc) (ttl : time.Duration) (γt γf : GName),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg ∗
      auth.tokAuth γt γf ∅ }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.newTokenProviderSimple)) (Val #lg))
      (Val #iw)) (Val #ttl))
  {{ (p : Loc), RET #p; auth.tsF go!"indexWaiter" p ↦□ iw ∗
      ((⌜sint.Z ttl ≤ 0⌝ ∗
          auth.tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} (null : Loc)) ∨
        ⌜p ≠ null⌝ ∗ auth.simpleOk p γt γf ∗ auth.simpleAdmin p) }}

end spec

end EtcdGrove
end Perennial
