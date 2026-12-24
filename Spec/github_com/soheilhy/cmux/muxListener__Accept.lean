/-
`muxListener.Accept()` (`cmux.go`): the next connection of the listener's channel, or an error once the mux is closed or its
`Serve` returned.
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
abbrev cmux.muxListener.Accept.spec : Prop :=
  ∀ (v : cmux.muxListener) (γ : ChanNames) (γs γc : GName) (C : GoInterface → IProp GF) (γd : ChanNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.soheilhy.cmux ∗ cmux.isConnc v.connc' γ γs γc C ∗
      ownBroadcastChan v.donec' γd iprop(True) .Unknown }}
    (App (Val (v @!! cmux.muxListener.ty @!! go!"Accept")) (Val #()))
  {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
      (⌜err = interface.nil⌝ ∗ C c) ∨ netErrOk err }}

end spec

end EtcdGrove
end Perennial
