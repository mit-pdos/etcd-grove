/-
`(*cMux).handleErr(err)` (`cmux.go`): whether the mux goes on after `err`: its `Temporary()`, if it has one. (The handler is
`New`'s, which answers `true`.)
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
abbrev cmux.cMux.handleErr.spec : Prop :=
  ∀ (m : Loc) (l : GoInterface) (donec : Loc) (ii : GoInterfaceOk),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.muxFields m l donec ∗
      boolMethodOk ii go!"Temporary" }}
    (App (Val (m @!! go.GoType.PointerType cmux.cMux.ty @!! go!"handleErr")) (Val #(GoInterface.ok ii)))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial
