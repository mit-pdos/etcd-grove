/- Lean-first (no Rocq counterpart).

`rserver.ServerR`'s proof (hraft_robust: the restartable server machine's entry point; as `hraftnet.Server`'s,
`Server.lean`): `WellFormed(d)` holds (`K.hD`) and `i < len(d.Servers)`, so it runs `serverR(d, i + 1, dir)`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.ServerR
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.rserver.serverR
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.WellFormed

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet.rserver

open github_com.hashicorp.raft.examples.hraftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.rserver.Assumptions]
variable [π : NetProtoGS] [rsem : github_com.hashicorp.raft.Assumptions]
variable [disk_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]
variable [hpkg : github_com.hashicorp.raft.examples.hraftnet.Assumptions]
variable [bvi : go.BasicIntoValInj]
variable [net.rpc.Assumptions] [rpcpkg : github_com.hashicorp.raft.examples.hraftnet.rpctransport.Assumptions] [svcpkg : github_com.hashicorp.raft.examples.hraftnet.service.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem ServerR.wp_proof (wp_WellFormed : hraftnet.WellFormed.spec (GF := GF))
    (wp_serverR : serverR.spec (GF := GF)) : ServerR.spec (GF := GF) := by
  intro hTB K dv i rg hi
  wp_start as ⟨#Hrepr, #Hsh, Hboot, %Hb, Htt, #Hinv, Hmain⟩
  ihave #Hsv : (dv.Servers' ↦*□ K.D.servers.map hraft_dist.Member.val) $$ []
  · iunfold hraft_dist.deployRepr at Hrepr
    icases Hrepr with ⟨#H, -⟩
    iexact H
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsv
  simp only [List.length_map] at Hlen
  have hL : (K.D.ns : Int) = sint.Z dv.Servers'.len := by
    rw [show K.D.ns = K.D.servers.length from rfl, Hlen.1]; exact Int.toNat_of_nonneg Hlen.2
  have hns : K.D.ns ≤ 255 := K.hD.ns_le
  ihave #Hhp : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet $$ []
  · iPkgInit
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
  wp_apply (wp_serverR hTB K dv (i + 1) rg (by omega) (by omega)) $$ [Hboot Htt Hmain]
  · iframe #; iframe; ipureintro; exact Hb
  iapply HΦ; itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet.rserver

end Perennial
