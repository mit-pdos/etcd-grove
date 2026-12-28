/-
`cmux.New(l)` (`cmux.go`): a mux over the listener `l`, whose right to serve it takes (`cmux.muxOpen_root` gives it back).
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
abbrev cmux.New.spec : Prop :=
  ∀ (l : GoInterface) (la : GoString) (P Q : GoString → Proto GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ lisServe l (netAccepted la P Q) }}
    (App (Val (@! cmux.New)) (Val #l))
  {{ (m : Loc), RET #(interface.mkOk (go.GoType.PointerType cmux.cMux.ty) #m); cmux.muxOpen m l la P Q }}

end spec

end EtcdGrove
end Perennial
