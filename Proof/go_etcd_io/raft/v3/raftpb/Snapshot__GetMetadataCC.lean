/-
Proof of `Spec/go_etcd_io/raft/v3/raftpb/Snapshot__GetMetadataCC.lean` (walcu C12, 2026-12-12).
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Snapshot__GetMetadataCC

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

theorem raftpb.Snapshot.GetMetadata.wp_proofCC :
    raftpb.Snapshot.GetMetadata.specCC (GF := GF) (hG := hG) := by
  intro p dq s
  wp_start as Hs
  iunfold ownSnapCC at Hs
  icases Hs with ⟨%ds, %pm, %Hnn, HD, Hd, HM, Hm, Hpb⟩
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hnn
  · iapply HΦ
    iframe Hm
    iintro Hm
    iunfold ownSnapCC
    iexists ds, pm
    isplitr
    · ipureintro; exact Hnn
    iframe

end proof

end EtcdGrove
end Perennial
