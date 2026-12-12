/- Lean-first (no Rocq counterpart).

`crypto/sha1.New`'s spec (a library gap: Perennial has no spec of it; `notes/chord-gochord-notes.md`,
§3): a fresh `*digest` that has absorbed nothing, as a `hash.Hash`. To move to Perennial.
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
abbrev crypto.sha1.New.spec : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.sha1 }}
      (App (Val (@! crypto.sha1.New)) (Val #()))
    {{ (d : Loc), RET #(interface.mkOk (go.GoType.PointerType crypto.sha1.digest.ty) #d);
        ∃ v : crypto.sha1.digest, d ↦ v ∗ ⌜crypto.sha1.absorbed v []⌝ }}

end spec

end Perennial
