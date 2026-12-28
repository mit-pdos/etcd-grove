/-
`auth.NewTokenProvider(lg, opts, indexWaiter, ttl)` (`store.go`). Lean-first (no Rocq counterpart);
the server-construction unit, stage N0 (2026-10-16, D13: `notes/decisions.md`), for `NewServer`.
Settled at unit N1 (2026-10-17) as an axiom at the trust boundary; proved since the auth plan's E2g
(2026-10-25, `Proof/go_etcd_io/etcd/server/v3/auth/NewTokenProvider.lean`): `decomposeOpts`, the
simple and no-op providers' constructors proved, the JWT provider's an axiom
(`newTokenProviderJWT`), and the simple provider's facts added to the post. Since 2026-12-28 the token
type `"jwt"` is excluded by a premise and that axiom is gone: a server with JWT tokens is **not covered**
(no server of ours was: `NewServer`'s premise is `cfg.AuthToken = "simple"`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenSimpleAdmin
public import Proof.go_etcd_io.etcd.server.v3.auth.TokenOff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `NewTokenProvider(lg, opts, iw, ttl)`, for options whose token type is not `"jwt"` (the JWT provider's
constructor, over `crypto` and `golang-jwt`, is not translated): a token provider, or an error (an invalid
`opts`): on success the provider is not nil (`*tokenSimple`, `*tokenNop`: a typed pointer in the
interface). For the options `"simple"` and a positive TTL (2026-10-25, the auth plan's E2g) the
provider is the simple one, with `newTokenProviderSimple`'s facts: its index waiter `iw`
(read-only; the provider's `info` calls it, whose contract, `simpleWaitOk`, its caller states) and,
under fresh names, `simpleOk`, `simpleAdmin` and the rights' authority, from which
`tokenSimple_okA` gives the token provider's contract. Otherwise, on success, the provider a
disabled auth store needs (`auth.tokenProviderOff`, `NewAuthStore`'s premise: one of the package's
three providers, the simple one with the admin half of its keeper field; #89 step 1c, 2026-12-05,
`notes/axiom-review/newauthstore-reqclause.md`, D: until then `NewAuthStore` took only `tp ≠ nil`);
in the simple case it follows from `simpleOk ∗ simpleAdmin` (`auth.tokenProviderOff_simple`). No path panics (`decomposeOpts`'s
`strings.Split` has a first field). The logger is nil or a zap logger (`zapLoggerOrNil`; premise fixes 6): Go
logs under `lg != nil`, and the providers replace nil by `zap.NewNop()`. -/
abbrev auth.NewTokenProvider.spec : Prop :=
  ∀ (lg : Loc) (opts : GoString) (iw : GoFunc) (ttl : time.Duration),
  (_root_.Perennial.strings.split opts go!",").head! ≠ go!"jwt" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewTokenProvider)) (Val #lg))
      (Val #opts)) (Val #iw)) (Val #ttl))
  {{ (tp err : GoInterface), RET (PairV #tp #err);
      ⌜err = GoInterface.nil → tp ≠ GoInterface.nil⌝ ∗
      ((⌜opts ≠ go!"simple" ∨ sint.Z ttl ≤ 0⌝ ∗ (⌜err = GoInterface.nil⌝ -∗ auth.tokenProviderOff tp)) ∨
        ∃ (p : Loc) (γt γf : GName), ⌜err = GoInterface.nil ∧
          tp = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p⌝ ∗
          auth.tsF go!"indexWaiter" p ↦□ iw ∗ auth.simpleOk p γt γf ∗ auth.simpleAdmin p ∗
          ghostMapAuth γt 1 (∅ : GMap GoString GoString)) }}

/-- **`NewTokenProvider` at the caller's token names** (#50 F7 S2, P-A1): `spec` with the issued tokens'
authority `auth.tokAuth γt γf ∅` given (the distributed start's) in place of allocated by the simple provider
(`newTokenProviderSimple.specAt`); its rights' authority stays the caller's. -/
abbrev auth.NewTokenProvider.specAt : Prop :=
  ∀ (lg : Loc) (opts : GoString) (iw : GoFunc) (ttl : time.Duration) (γt γf : GName),
  (_root_.Perennial.strings.split opts go!",").head! ≠ go!"jwt" →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ zapLoggerOrNil lg ∗
      auth.tokAuth γt γf ∅ }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.auth.NewTokenProvider)) (Val #lg))
      (Val #opts)) (Val #iw)) (Val #ttl))
  {{ (tp err : GoInterface), RET (PairV #tp #err);
      ⌜err = GoInterface.nil → tp ≠ GoInterface.nil⌝ ∗
      ((⌜opts ≠ go!"simple" ∨ sint.Z ttl ≤ 0⌝ ∗ (⌜err = GoInterface.nil⌝ -∗ auth.tokenProviderOff tp)) ∨
        ∃ (p : Loc), ⌜p ≠ null ∧ err = GoInterface.nil ∧
          tp = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.auth.tokenSimple.ty) #p⌝ ∗
          auth.tsF go!"indexWaiter" p ↦□ iw ∗ auth.simpleOk p γt γf ∗ auth.simpleAdmin p) }}

end spec

end EtcdGrove
end Perennial
