/-
`(*bufferedReader).reset(snif)` (`buffer.go`): the next `Read` starts at the first byte again.
-/
module

public import Proof.github_com.soheilhy.cmux.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

/-- See the file header. -/
abbrev cmux.bufferedReader.reset.spec : Prop :=
  ∀ (b : Loc) (Rd : Bool → List w8 → IProp GF) (snif : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.sniffReady b Rd }}
    (App (Val (b @!! go.GoType.PointerType cmux.bufferedReader.ty @!! go!"reset")) (Val #snif))
  {{ RET #(); cmux.sniffRd b Rd snif false [] }}

end spec

end EtcdGrove
end Perennial
