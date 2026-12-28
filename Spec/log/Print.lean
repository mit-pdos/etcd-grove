/-
`log.Print(args...)`: it returns; what it writes is not modelled. As `log.Println.spec` (`Net/Spec/log/Println.lean`).
Not proved: Perennial has only the function's name (`notes/perennial-changes.md`, "`log.Print` have no model").
-/
module

public import Perennial.Proof.log.Base
public import Perennial.Proof.fmt.Base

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
abbrev log.Print.spec : Prop :=
  ∀ (arg : GoSlice) (xs : List GoInterface) (dq : DFrac),
  _root_.Perennial.fmt.ArgsWf xs →
  {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ arg ↦*{dq} xs }}
    (App (Val (@! _root_.Perennial.log.Print)) (Val #arg))
  {{ RET #(); arg ↦*{dq} xs }}

end spec

end EtcdGrove
end Perennial
