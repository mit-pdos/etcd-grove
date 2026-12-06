/-
**The off-mode store's invariant** (#89 1d.2, 2026-12-05; `notes/specs-only/ledger.md`, the four "#89 1d.2"
entries): at an off mode `.offN γo` the store's invariant (`authInv`) is the small one its components'
off arms give (`guardQ`, `flagAt`, `cacheAt`, `beOkM`, `tokenProviderOk`, `tpAdmin`, `InvAuth.lean`): no
backend read contract (so the read resource `R` is unused), no provider contract, the guards holding the
fields whole. The lemmas the off-mode constructor (1d.5) and `authRecoverOk` (1d.4) use: the invariant
at any read resource, and the admin side's halves made from nothing.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace auth

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **The off-mode invariant does not depend on the read resource** (`beOkM` is `True` off): so
`Recover.spec` runs at the per-call read resource. -/
theorem authInv_off_R (st : Loc) (R R' : IProp GF) (γo : OffNames) :
    authInv (GF := GF) st R (.offN γo) = authInv st R' (.offN γo) := rfl

/-- The admin side's half of the flag off, from nothing (`flagAt` and the verdict at `false`). -/
theorem enabledHalf_off (st : Loc) (γo : OffNames) : ⊢ enabledHalf (GF := GF) st (.offN γo) := by
  unfold enabledHalf
  iexists false
  simp only [flagAt, enabledVerdict]
  isplitl <;> ipureintro <;> trivial

/-- The admin side's half of the cache off, from nothing (`cacheAt` is `True`, at a disabled state). -/
theorem cacheHalf_off (st : Loc) (γo : OffNames) : ⊢ cacheHalf (GF := GF) st (.offN γo) := by
  unfold cacheHalf
  iexists bootState
  simp only [cacheAt, authSnap]
  isplitl
  · itrivial
  · ipureintro; rfl

end defs

end auth
end EtcdGrove
end Perennial
