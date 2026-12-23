/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/putBytes.lean`. Lean-first (no
Rocq counterpart).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.putBytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]

theorem putBytes.wp_proof : putBytes.spec (GF := GF) (hG := hG) := by
  intro buf b B bs dq
  wp_start as ⟨HB, Hcap, Hb⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨#Hle, -⟩
  try wp_auto
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave Hn := slice_array (GF := GF) n_ptr _ _ (by decide) $$ n
  rw [show (zero_val (GoArray w8 8)).arr = List.replicate 8 (W8 0) ++ [] from rfl,
    show W64 (8 : Int) = W64 8 from rfl] at *
  simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 8 - W64 0 = W64 8 from rfl]
  try wp_auto
  wp_apply encoding.binary.wp_littleEndian_PutUint64 _ _ (List.replicate 8 (W8 0)) [] b.len rfl
    $$ [$Hn] as Hn
  try wp_auto
  simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
    show W64 8 - W64 0 = W64 8 from rfl, List.append_nil]
  wp_apply wp_slice_append buf B _ (u64Le b.len) (DFrac.own 1) $$ [$HB $Hcap $Hn] as %s1 ⟨Hs1, Hcap1, -⟩
  try wp_auto
  wp_apply wp_slice_append s1 _ b bs dq $$ [$Hs1 $Hcap1 $Hb] as %s2 ⟨Hs2, Hcap2, Hb⟩
  iapply HΦ
  iframe Hcap2 Hb
  have Hlen : b.len = W64 bs.length := by rw [Hbl.1]; word
  unfold putB
  rw [← Hlen, List.append_assoc]
  iexact Hs2

end proof

end kvraft
end EtcdGrove
end Perennial
