/-
`(*cMux).closeDoneChans()` (`cmux.go`): closes the mux's and its listeners' `donec`, those not closed yet.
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
abbrev cmux.cMux.closeDoneChans.spec : Prop :=
  ∀ (m : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.muxClosable m }}
    (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"closeDoneChans")) (Val #()))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
