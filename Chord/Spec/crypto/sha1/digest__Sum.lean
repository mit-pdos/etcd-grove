/- Lean-first (no Rocq counterpart).

`crypto/sha1.(*digest).Sum`'s spec (a library gap; `notes/chord-gochord-notes.md`, §3): `b` with the
SHA-1 hash of what `d` absorbed appended; `d` unchanged.
-/
module

public import Perennial.Proof.crypto.sha1.Base
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.sha1.Assumptions]

/-- See the file header. -/
abbrev crypto.sha1.digest.Sum.spec : Prop :=
  ∀ (d : Loc) (v : crypto.sha1.digest) (m : List w8) (b : GoSlice) (bs : List w8),
    crypto.fips140.GodebugFips140Off →
    crypto.sha1.absorbed v m →
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha1 ∗ d ↦ v ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"Sum")) (Val #b))
    {{ (s : GoSlice), RET #s; d ↦ v ∗ s ↦* (bs ++ crypto.sha1.sha1 m) ∗
        ownSliceCap w8 s (DFrac.own 1) }}

end spec

end Perennial
