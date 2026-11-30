/-
Lean-first (no Rocq counterpart).

# An `*RPCSender` is a `Sender` (#68 H2b, 2026-11-30)

`isSender_rpc`: from `RPCSender.Send`'s spec, an `*RPCSender` of `P` (`isRPCSender`), as the `Sender`
interface value the server passes to `NewSink`, delivers reports of `P` (`isSender`).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender__Send

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace HraftTrace

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode HraftCollect

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

/-- **An `*RPCSender` of `P` is a `Sender` of `P`.** -/
theorem isSender_rpc
    (wp_Send : github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender.Send.spec (GF := GF))
    (s : Loc) (P : ReportProto GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isRPCSender s P ⊢
      isSender ⟨go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.RPCSender.ty, #s⟩ P := by
  iintro ⟨#Hpkg, #Hs⟩
  unfold isSender
  imodintro
  iintro %p %w %va %Φ #Hp #Hown #Hsent %hf HΦ
  iapply wp_Send s P p w va $$ [$Hpkg $Hs $Hp $Hown $Hsent]
  · ipureintro; exact hf
  inext
  iintro Hok
  iapply HΦ $$ Hok

end laws

end HraftTrace
end EtcdGrove
end Perennial
