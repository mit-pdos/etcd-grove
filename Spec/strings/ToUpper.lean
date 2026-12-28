/-
`strings.ToUpper(s)` of an ASCII string: each lower-case letter becomes its upper case. (The Unicode path is not covered;
the bound is `strings.Builder.Grow`'s in Perennial.) A case of Perennial's `strings.ToUpper.spec`,
proved there (`strings.wp_ToUpper`); a proof that needs it takes this spec as a hypothesis; linked as `strings.ToUpper.specAscii_holds` (`Proof/strings/StdLinked.lean`).
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev strings.ToUpper.specAscii : Prop :=
  ∀ (s : GoString), (∀ c ∈ s, c.toNat < 128) → s.length < 2 ^ 61 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
    (App (Val (@! _root_.Perennial.strings.ToUpper)) (Val #s))
  {{ RET #(s.map fun c => if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c - 32 else c); True }}

end spec

end EtcdGrove
end Perennial
