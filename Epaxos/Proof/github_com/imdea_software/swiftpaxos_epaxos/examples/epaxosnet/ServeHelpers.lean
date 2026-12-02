/-
The proofs of the servers' helpers (`ServeDefs.lean`): `digit`, `nodeConfig` (over `digit.spec`).
(`host`'s and `itoa`'s are `host.lean`, `itoa.lean`.)
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet.ServeDefs
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

namespace github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

open github_com.imdea_software.swiftpaxos_epaxos

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [examples.epaxosnet.Assumptions] [master.Assumptions] [epaxos.Assumptions]
variable [log.Assumptions] [net.http.Assumptions]

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem digit.wp_proof : digit.spec (GF := GF) (hG := hG) := by
  intro n
  wp_start
  wp_auto
  wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.byte))))
    (Val (LiteralValueV _)))
  iapply wp_slice_literal (V := w8) (t := go.byte) [W8 (uint.Z (W64 48 + n % W64 10))]
  wp_auto
  rw [show go.arrayLiteralSize [KeyedElement none
    (ElementExpression go.byte #(W8 (uint.Z (W64 48 + n % W64 10))))] = 1 from rfl]
  isplitl []
  · ipureintro; rfl
  iintro %sl_ptr ⟨Htmp, -⟩
  wp_apply wp_bytes_to_string $$ [$Htmp] as -
  iapply HΦ; itrivial

theorem nodeConfig.wp_proof (wp_digit : digit.spec (GF := GF) (hG := hG)) :
    nodeConfig.spec (GF := GF) (hG := hG) := by
  intro id port
  wp_start
  wp_auto
  wp_apply wp_digit id
  iapply HΦ
  iexists _
  iframe
  ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩

end proof

end github_com.imdea_software.swiftpaxos_epaxos.examples.epaxosnet

end Perennial
