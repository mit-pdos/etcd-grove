/-
**The token provider a disabled auth store uses** (`auth.tokenProviderOff`; #89 step 1c, 2026-12-05,
`notes/axiom-review/newauthstore-reqclause.md`, D). Lean-first (no Rocq counterpart).

`auth.NewAuthStore`'s axiom (the store in the mode `off`; deleted 2026-12-10, unused) took only `tp ≠ nil` of its token provider,
false of Go: a type outside the package implements `auth.TokenProvider` by embedding the interface
(`struct{ auth.TokenProvider }{}`, non-nil, its methods dereferencing a nil interface), and the
disabled store's `UserDelete`/`UserChangePassword` of an existing user call
`as.tokenProvider.invalidateUser` unconditionally (`store.go:492`, `:534`): a nil dereference
(`examples/axiomcx/newauthstorereqclause`, `TestEmbeddedNilTokenProviderPanics`). The store takes
instead one of the package's three providers, with what `invalidateUser`, the one method a disabled
store calls on it, needs. `NewTokenProvider`'s proved post gives it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.TokenSimpleAdmin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

namespace auth

section pred
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A token provider a disabled auth store can use** (#89 step 1c): one of the package's three
providers (what `NewTokenProvider` returns), with what the only method a disabled store calls on it,
`invalidateUser` (`UserDelete`, `UserChangePassword`), needs not to panic: for `*tokenNop` and
`*tokenJWT` nothing (their `invalidateUser` is empty, `nop.go:25`, `jwt.go:39`, and does not
dereference the receiver); for `*tokenSimple` (`simple_token.go:146-158`, which reads the keeper field
outside the mutex, returns on `nil`, else takes `simpleTokensMu` and deletes the user's tokens from the
map and the keeper) the admin side's half of the keeper field (so no `enable`/`disable`, which write it
with both halves, runs meanwhile) and, for a keeper that is set, the provider's mutex (`simpleOk`,
whose lock invariant holds the other half and the keepers' maps). The store calls nothing else on the
provider while disabled: `enable`/`disable`/`info`/`assign` only with auth enabled. -/
def tokenProviderOff (tp : GoInterface) : IProp GF :=
  iprop(∃ p : Loc,
    ⌜tp = interface.mkOk (go.GoType.PointerType tokenNop.ty) #p ∨
      tp = interface.mkOk (go.GoType.PointerType tokenJWT.ty) #p⌝ ∨
    (⌜tp = interface.mkOk (go.GoType.PointerType tokenSimple.ty) #p⌝ ∗
      ∃ k : Loc, tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} k ∗
        (⌜k = null⌝ ∨ ∃ γt γf : GName, simpleOk p γt γf)))

/-- The no-op provider. -/
theorem tokenProviderOff_nop (p : Loc) :
    ⊢ tokenProviderOff (GF := GF) (interface.mkOk (go.GoType.PointerType tokenNop.ty) #p) := by
  iunfold tokenProviderOff
  iexists p
  ileft; ipureintro; left; rfl

/-- The JWT provider (any pointer: its `invalidateUser` does not dereference it). -/
theorem tokenProviderOff_jwt (p : Loc) :
    ⊢ tokenProviderOff (GF := GF) (interface.mkOk (go.GoType.PointerType tokenJWT.ty) #p) := by
  iunfold tokenProviderOff
  iexists p
  ileft; ipureintro; right; rfl

/-- The simple provider with its mutex and the admin side's share (`NewTokenProvider`'s, TTL
positive). -/
theorem tokenProviderOff_simple (p : Loc) (γt γf : GName) :
    simpleOk (GF := GF) p γt γf ∗ simpleAdmin p ⊢
      tokenProviderOff (interface.mkOk (go.GoType.PointerType tokenSimple.ty) #p) := by
  iintro ⟨#Hok, Had⟩
  iunfold simpleAdmin at Had
  icases Had with ⟨%k, Hk, -⟩
  iunfold tokenProviderOff
  iexists p
  iright
  isplitr
  · ipureintro; rfl
  iexists k
  iframe Hk
  iright
  iexists γt, γf
  iexact Hok

/-- The simple provider no keeper ever set (`NewTokenProvider`'s, TTL not positive): the admin
half of the keeper field at `nil`. -/
theorem tokenProviderOff_simpleNil (p : Loc) :
    tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} (null : Loc) ⊢
      tokenProviderOff (GF := GF) (interface.mkOk (go.GoType.PointerType tokenSimple.ty) #p) := by
  iintro Hk
  iunfold tokenProviderOff
  iexists p
  iright
  isplitr
  · ipureintro; rfl
  iexists null
  iframe Hk
  ileft; ipureintro; rfl

/-- Not nil. -/
theorem tokenProviderOff_ne_nil (tp : GoInterface) :
    tokenProviderOff (GF := GF) tp ⊢ ⌜tp ≠ GoInterface.nil⌝ := by
  iintro H
  iunfold tokenProviderOff at H
  icases H with ⟨%p, (%Ht | ⟨%Ht, -⟩)⟩
  · ipureintro
    rcases Ht with Ht | Ht <;> (subst Ht; simp)
  · ipureintro; subst Ht; simp

end pred

end auth

end EtcdGrove
end Perennial
