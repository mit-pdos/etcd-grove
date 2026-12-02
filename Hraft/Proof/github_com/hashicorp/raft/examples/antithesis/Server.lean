/-
Lean-first (no Rocq counterpart). #68 H2b (helper sv, 2026-11-30): `antithesis.Server`'s proof:
`WellFormed(d)` (false: return), `i` against the number of servers (out of range: return), then
`server(d, i + 1)` from the share.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.Server
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.server
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.WellFormed

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [π : Net.NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)] [htb : ThreadBoundLe GF (2 ^ 28)]

set_option goose.wp.extras true

theorem Server.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF))
    (wp_server : server.spec (GF := GF)) : Server.spec (GF := GF) := by
  intro hTB v D i
  wp_start as ⟨#Hd, Hboot, %Hb, Htt, Hsh⟩
  wp_auto
  wp_apply (wp_WellFormed v D) $$ []
  · iframe #
  by_cases hwf : hraft_ant.wellFormed D
  rotate_left
  · rw [decide_eq_false hwf]
    wp_auto
    iapply HΦ; itrivial
  rw [decide_eq_true hwf]
  ihave #Hk := Hd
  iunfold hraft_ant.deployRepr at Hk
  icases Hk with ⟨#Hkit, -⟩
  iunfold hraft_dist.deployRepr at Hkit
  icases Hkit with ⟨#Hs, -⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  have hns := hwf.1.ns_le
  have hul : uint.Z v.Cluster'.Servers'.len = D.cluster.ns := by
    have h3 : ((sint.nat v.Cluster'.Servers'.len : Nat) : Int) = sint.Z v.Cluster'.Servers'.len :=
      Int.toNat_of_nonneg Hls.2
    have h4 : D.cluster.ns = sint.nat v.Cluster'.Servers'.len := Hls.1
    have : 0 ≤ sint.Z v.Cluster'.Servers'.len := Hls.2
    have : sint.Z v.Cluster'.Servers'.len = D.cluster.ns := by omega
    word
  wp_auto
  wp_if_destruct
  · iapply HΦ; itrivial
  have hi : uint.nat i < D.cluster.ns := by word
  have hwi : hraft_ant.wellFormed D ∧ uint.nat i < D.cluster.ns := ⟨hwf, hi⟩
  ispecialize Hsh $$ %hwi
  icases Hsh with ⟨%T, Hsh⟩
  ihave %HT : ⌜D.cluster = T.K.D⌝ $$ [Hsh]
  · iunfold antSrvShare at Hsh
    icases Hsh with ⟨%H, -⟩
    ipureintro; exact H.2.2.1
  have hw : i + W64 1 = W64 ((uint.nat i + 1 : Nat) : Int) := by word
  rw [hw]
  wp_apply (wp_server hTB T v D (uint.nat i + 1) (by omega) (by rw [← HT]; omega) hwf) $$ [Hsh Hboot Htt]
  · iframe #; iframe; ipureintro; exact Hb
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis

end Perennial
