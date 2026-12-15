/- Lean-first (no Rocq counterpart).

`r.Lookup(n, key)` (`chord.go`): up to `n` successors of `key`'s hash, found by the ring `r` (over
the vnodes `ok`), or an error. **Lookup safety** (the case study's property): the answer, when there
is no error, is 1 to `n` vnodes, none nil, each an `ok` vnode (`vnodePtr ok`), with ids sorted
clockwise from the key's SHA-1 hash, strictly (`ptrsSorted`: so no vnode twice; since 2026-12-15,
`issues/go-chord-lookup-repeats-vnodes`); it need not be the key's true successors
(`notes/chord-plain-plan.md` §1). The
answer's slice is read-only; the key is read only. SHA-1 must not panic (phase 2 interface,
`notes/chord-plain-plan.md` §7).
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev Ring.Lookup.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r : Loc) (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRing ok r ∗ key ↦*{dq} kb ∗ threadTok }}
    (App (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"Lookup"))
      (Val #n)) (Val #key))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); key ↦*{dq} kb ∗ threadTok ∗
      (⌜err ≠ interface.nil⌝ ∨
        (⌜err = interface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ⌜1 ≤ ps.length ∧ ps.length ≤ sint.nat n⌝ ∗ ([∗list] p ∈ ps, vnodePtr ok p) ∗
          ptrsSorted (crypto.sha1.sha1 kb) ps)) }}

end spec

end github_com.armon.go_chord

end Perennial
