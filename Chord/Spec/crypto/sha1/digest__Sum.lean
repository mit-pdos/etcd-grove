/- Lean-first (no Rocq counterpart).

`crypto/sha1`'s `(*digest).Sum(nil)` spec, which Perennial lacks (`notes/chord-chordnet-notes.md`,
library gaps): the SHA-1 digest of what the digest has absorbed, in a new slice the caller owns; the
digest is unchanged. Only `Sum(nil)` (what `chordnet.VnodeId` calls). SHA-1 must not panic: the
`fips140` GODEBUG setting is unset or `off`.
-/
module

public import Perennial.Proof.crypto.sha1.Base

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
  ∀ (d : Loc) (v : crypto.sha1.digest) (m : List w8),
    crypto.fips140.GodebugFips140Off →
    crypto.sha1.absorbed v m →
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha1 ∗ d ↦ v }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"Sum")) (Val #slice.nil))
    {{ (s : GoSlice), RET #s; d ↦ v ∗ s ↦* crypto.sha1.sha1 m }}

end spec

end Perennial
