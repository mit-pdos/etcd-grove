/-
**Trust-boundary axiom** (dsv-fix4, mit-pdos/etcd-grove#49 fix 4): the package-level `Seed(seed)`
returns, nothing claimed (`math.rand.Seed.spec`, `Spec.lean`). Perennial translates `Seed` names
only (`Perennial/Code/math/rand.toml`). Go's `rand.go` (go1.27.3, lines 400-430): `Seed` reads the
`randseednop` GODEBUG setting and, unless it is `"0"`, returns at once (the default for a main module declaring go 1.24 or later; the kits' `go.mod`s declare
`go 1.27`).
**Environment claim**: the deployment does not set `GODEBUG=randseednop=0`, so `Seed` does nothing:
no precondition, no panic, nothing returned, no state changed (in particular the global generator
stays the runtime's, as Perennial's `isPkgInit math.rand` invariant says). (With
`randseednop=0` Go would reseed a `lockedSource` and swap it into `globalRandGenerator`, which that
invariant does not describe.) The statement premises `gryff.lib.RandSeedHyp` (gryff) and `raxos.hyp.RandHyp`
(QuePaxa, its own copy of the same triple) until dsv-fix4. Review:
`notes/axiom-review/dsv-fix4/math-rand-seed.md`.

(etcd-grove#94 pinP, 2026-12-16) The axiom is `math.rand.Seed.implOk`, of Perennial's `opaque` body
`math.rand.Seed.impl`, with the witness `math.rand.Seed.implOk_witness`; `math.rand.Seed.wp_proof` is a
theorem from it.
-/
module

public import Proof.math.rand.Spec

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section ax
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `math.rand.Seed.spec` (`Proof/math/rand/Spec.lean`) of a body `impl` in place of the table entry. -/
abbrev math.rand.Seed.implSpec (impl : val) : Prop :=
  ∀ (seed : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.rand }}
      (App (Val impl) (Val #seed))
    {{ RET #(); True }}

include sem in
/-- **Trust-boundary axiom** (the file header).

(etcd-grove#94 pinP, 2026-12-16) Stated of the `opaque` body `math.rand.Seed.impl` (Perennial's
`TrustedCode/math/rand.lean`, goose `trusted`), to which `math/rand`'s `Assumptions` pin the table entry
(`Seed_unfold`); until then the axiom `math.rand.Seed.wp_proof` over the entry itself, which an instance
could bind to another body. -/
axiom math.rand.Seed.implOk [_root_.Perennial.math.rand.Assumptions] :
  math.rand.Seed.implSpec (GF := GF) (hG := hG) _root_.Perennial.math.rand.Seed.impl

/-- **A model of `math.rand.Seed.impl`**: the body that returns at once (what Go's `Seed` does unless
`GODEBUG=randseednop=0`, the file header) has `math.rand.Seed.implSpec`, in every semantics instance, so
interpreting the `opaque` as it turns `math.rand.Seed.implOk` into this theorem. -/
theorem math.rand.Seed.implOk_witness :
    math.rand.Seed.implSpec (GF := GF) (hG := hG) (λ: "seed", #() : val) := by
  intro seed
  wp_start
  try wp_auto
  iapply HΦ
  itrivial

end ax

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : _root_.Perennial.math.rand.Assumptions]

/-- `math.rand.Seed.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem math.rand.Seed.wp_proof : math.rand.Seed.spec (GF := GF) (hG := hG) := by
  unfold math.rand.Seed.spec
  simp only [func_unfold]
  exact math.rand.Seed.implOk

end link

end Perennial
