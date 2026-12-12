/- Lean-first (no Rocq counterpart).

`crypto/sha1.(*digest).Size`'s spec (a library gap; `notes/chord-gochord-notes.md`, §3): `20`.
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
abbrev crypto.sha1.digest.Size.spec : Prop :=
  ∀ (d : Loc),
    {{ (True : IProp GF) }}
      (App (Val (d @!! go.GoType.PointerType crypto.sha1.digest.ty @!! go!"Size")) (Val #()))
    {{ RET #(W64 20); True }}

end spec

end Perennial
