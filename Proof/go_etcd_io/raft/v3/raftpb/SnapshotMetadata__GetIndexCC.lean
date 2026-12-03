/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__GetIndexCC.lean` (bootstrap restart S4-A,
2026-12-02).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.SnapshotMetadata__GetIndexCC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem raftpb.SnapshotMetadata.GetIndex.wp_proofCC :
    raftpb.SnapshotMetadata.GetIndex.specCC (GF := GF) (hG := hG) := by
  intro p dq o
  wp_start as Hm
  cases o with
  | none =>
    simp only [smOptCC, Option.map_none, Option.getD_none]
    icases Hm with %Hp
    subst Hp
    wp_auto
    rw [show (W64 0) = metaZero.Index' from rfl]
    iapply HΦ
    ipureintro; rfl
  | some m =>
    simp only [smOptCC, Option.map_some, Option.getD_some]
    rw [show m.model.Index' = m.index.getD (zero_val w64) from rfl]
    unfold smPtsCC
    icases Hm with ⟨%pc, %pi, %pt, %Hnn, HC, Hc, HI, #cI, HT, #cT, #Hpb⟩
    ihave #cR := optCell_cellRO pi m.index $$ cI
    wp_auto
    wp_if_destruct
    · exact absurd rfl Hnn
    ihave (⟨%Hq, %Hv⟩ | ⟨#Hq, %Hqn⟩) := cellRO_cases $$ cR
    · subst Hq
      wp_auto
      rw [show (W64 0) = m.index.getD (zero_val w64) from Hv.symm]
      iapply HΦ
      iexists pc, null, pt
      iframe HC Hc HI cI HT cT Hpb
      ipureintro; exact Hnn
    · wp_if_destruct
      · exact absurd rfl Hqn
      · iapply HΦ
        iexists pc, pi, pt
        iframe HC Hc HI cI HT cT Hpb
        ipureintro; exact Hnn

end proof

end EtcdGrove
end Perennial
