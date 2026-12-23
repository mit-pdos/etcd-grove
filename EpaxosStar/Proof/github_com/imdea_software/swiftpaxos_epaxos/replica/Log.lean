-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/replica/Log.lean` (etc/copy-part.py; rerun it, do not edit).
/-
The framework's logging through its embedded logger (`r.Println`, `r.Printf`, `r.Fatal`), from
`dlog`'s specs (non-verbose logger).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.replica.Core
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Interface.Misc

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model hiding Msg Prepare PrepareReply PreAccept PreAcceptReply Accept AcceptReply ValidateOK Waiting Msg.prepare Msg.prepareReply Msg.preAccept Msg.preAcceptReply Msg.accept Msg.acceptReply Msg.commit Msg.validate Msg.validateOK Msg.waiting
open wmsg

attribute [local instance] GooseGlobalGS.gooseInvGS

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]

/-- `r.Println(v...)`: the method of the `*dlog.Logger` that the framework embeds. -/
theorem wp_rPrintln (hP : dlog.Logger.Println.spec (GF := GF)) (γ : EpNames) (r : Loc) (id : Nat)
    (L : List GoString) (p : FwPtrs) (v : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.dlog ∗
        fwRO γ r id L p }}
      (App (Val (p.logger @!! go.GoType.PointerType dlog.Logger.ty @!! go!"Println")) (Val #v))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hro⟩ HΦ
  ihave #Hro' := fwRO_def $$ Hro
  iunfold fwRODef at Hro'
  icases Hro' with ⟨#HLog, #HLogv, -⟩
  rw [dlog_zero_logger] at *
  iapply (hP p.logger null _) $$ [$Hpkg $HLogv]
  inext; iintro -; iapply HΦ; itrivial

/-- `r.Printf(f, v...)`: the method of the `*dlog.Logger` that the framework embeds. -/
theorem wp_rPrintf (hP : dlog.Logger.Printf.spec (GF := GF)) (γ : EpNames) (r : Loc) (id : Nat)
    (L : List GoString) (p : FwPtrs) (f : GoString) (v : GoSlice) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos_epaxos.dlog ∗
        fwRO γ r id L p }}
      (App (App (Val (p.logger @!! go.GoType.PointerType dlog.Logger.ty @!! go!"Printf")) (Val #f))
        (Val #v))
    {{ RET #(); True }} := by
  iintro %Φ ⟨#Hpkg, #Hro⟩ HΦ
  ihave #Hro' := fwRO_def $$ Hro
  iunfold fwRODef at Hro'
  icases Hro' with ⟨#HLog, #HLogv, -⟩
  rw [dlog_zero_logger] at *
  iapply (hP p.logger null _ _) $$ [$Hpkg $HLogv]
  inext; iintro -; iapply HΦ; itrivial

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
