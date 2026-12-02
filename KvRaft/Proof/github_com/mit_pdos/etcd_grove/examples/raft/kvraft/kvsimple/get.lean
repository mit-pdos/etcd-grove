/- Lean-first (no Rocq counterpart).
`get`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.get
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.propose
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.EncodeOp

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

theorem get.wp_proof (wp_EncodeOp : kvraft.EncodeOp.spec (GF := GF) (hG := hG))
    (wp_propose : propose.spec (GF := GF) (hG := hG)) :
    get.spec (GF := GF) (hG := hG) := by
  intro γ cf d ls k x Hk
  wp_start as ⟨#Hc, #Hinv, Hopn, Hx⟩
  ihave #Hkv : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.raft.kvraft $$ []
  · iPkgInit
  wp_auto_lc 1
  wp_apply wp_EncodeOp (W64 2) (W8 2) k go!"" Hk (by decide) as %op ⟨Hops, -⟩
  imod ownSlice_persist op _ _ $$ Hops with #Hops
  ihave Hau := opAu_own γ (raft_kvreconf.kvNext (W8 2) k go!"") k x $$ Hx
  have Hk64 : (k.length : Int) < 2 ^ 64 := by omega
  imod kd_mint γ (W64 1) (W8 2) k go!"" _ ⊤ CoPset.subseteq_top (by decide) Hk64 $$ Hinv Hopn Hlc1 Hau
    with ⟨Hopn, %γp, #Hop, #Hsp, Htok⟩
  have h12 : (W64 1 + W64 1 : w64) = W64 2 := by decide
  rw [h12]
  have Hlen : ((raft_kvreconf.encodeOp (W64 2) (W8 2) k go!"").length : Int) + 17 < 2 ^ 63 := by
    rw [raft_kvreconf.encodeOp_length]; simp; omega
  wp_apply wp_propose γ cf d ls op _ γp _ Hlen $$ [$Hc $Hinv $Hops $Hop $Hsp $Htok] as %r ⟨%Hr, Hx⟩
  have hN : raft_kvreconf.kvNext (W8 2) k go!"" x = x := by
    simp [raft_kvreconf.kvNext, raft_kvreconf.opPutB]
  rw [hN] at Hr
  rw [hN]
  try wp_auto
  iapply HΦ
  iframe Hopn Hx
  ipureintro; exact Hr

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
