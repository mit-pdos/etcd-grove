/- Lean-first (no Rocq counterpart).

`hraftnet.Server`'s proof (the hraft kit's server machine's entry point; notes/dsv-hraft.md, "The
deployment"): `WellFormed(d)` holds (`K.hD`) and `i < len(d.Servers)`, so it runs `server(d, i + 1)`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.Server
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.server
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [bvi : go.BasicIntoValInj]
variable [net.rpc.Assumptions] [rpcpkg : rpctransport.Assumptions] [svcpkg : service.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem Server.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_server : server.spec (GF := GF)) : Server.spec (GF := GF) := by
  intro hTB K dv i hi
  wp_start as ⟨#Hrepr, Hsh, Hboot, %Hb, Htt⟩
  ihave #Hsv : (dv.Servers' ↦*□ K.D.servers.map hraft_dist.Member.val) $$ []
  · iunfold hraft_dist.deployRepr at Hrepr
    icases Hrepr with ⟨#H, -⟩
    iexact H
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsv
  simp only [List.length_map] at Hlen
  have hL : (K.D.ns : Int) = sint.Z dv.Servers'.len := by
    rw [show K.D.ns = K.D.servers.length from rfl, Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
  have hns : K.D.ns ≤ 255 := K.hD.ns_le
  wp_auto
  wp_apply (wp_WellFormed dv K.D)
  · iframe #
  rw [decide_eq_true K.hD]
  wp_auto
  wp_if_destruct
  · exfalso; word
  try wp_auto
  have hw : W64 (i : Int) + W64 1 = W64 ((i + 1 : Nat) : Int) := by word
  rw [hw]
  wp_apply (wp_server hTB K dv (i + 1) (by omega) (by omega)) $$ [Hsh Hboot Htt]
  · iframe #; iframe; ipureintro; exact Hb
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
