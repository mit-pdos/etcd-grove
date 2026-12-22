/-
Ported from dsverify-lab examples/swiftpaxos/proof/Proof/swiftnet/Addr.lean (lab master 915f964, run swift-n2nofast-1; notes/dsv-swiftpaxos.md).
-/
/-
`swiftnet.go`'s `digits` (some string: the replicas' aliases) and `nodeConfig` (a server's plain
configuration; spec in `ServersSpecs.lean`). (Was `Addr.lean`, with the kit's `Addrs`, `host`,
`port` and `at` on the literal addresses: `host`, `port`, `RPCAddr` are proved over any address in
their own files, `host.lean`, `port.lean`, `RPCAddr.lean`.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.examples.swiftnet.ServersSpecs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section proof
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [SwiftNetPkgState GF] [examples.swiftnet.Assumptions]

set_option goose.wp.extras true

/-- `digits(n)`: some string (its value is not needed here). -/
theorem digits.wp_proof (n : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.imdea_software.swiftpaxos.examples.swiftnet }}
      (App (Val (@! examples.swiftnet.digits)) (Val #n))
    {{ (s : GoString), RET #s; True }} := by
  induction h : uint.nat n using Nat.strongRecOn generalizing n with
  | _ k ih =>
  wp_start
  wp_auto
  wp_if_destruct
  · wp_bind (App (Val (GoInstruction (CompositeLiteral (go.GoType.SliceType go.byte))))
      (Val (LiteralValueV _)))
    iapply wp_slice_literal (V := w8) (t := go.byte) [W8 (uint.Z (W64 48 + n))]
    wp_auto
    isplitl []
    · ipureintro; rfl
    iintro %lit_ptr ⟨Hlit, -⟩
    wp_apply wp_bytes_to_string _ [W8 (uint.Z (W64 48 + n))] $$ [$Hlit] as -
    wp_end
  · wp_apply ih (uint.nat (n / W64 10)) (by rw [← h]; word) (n / W64 10) rfl as %s1 -
    wp_apply ih (uint.nat (n % W64 10)) (by rw [← h]; word) (n % W64 10) rfl as %s2 -
    wp_end

theorem nodeConfig.wp_proof : nodeConfig.spec (GF := GF) := by
  intro al port v
  wp_start
  iapply Iris.wp_fupd
  wp_auto
  ihave ⟨Hc, %Hcn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$r0»
  ihave ⟨Hp, %Hpn⟩ := typedPointsto_not_null_dup _ _ _ $$ «$v7»
  ipersist Hc
  ipersist Hp
  imodintro
  iapply HΦ
  iframe Hc
  unfold config.plain
  iexists _, _
  iframe Hc Hp
  ipureintro
  refine ⟨Hcn, Hpn, rfl, rfl, rfl, rfl, rfl, rfl⟩

end proof

end Perennial.github_com.imdea_software.swiftpaxos
