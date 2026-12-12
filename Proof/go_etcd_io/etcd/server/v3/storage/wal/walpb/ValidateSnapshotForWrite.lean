/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/ValidateSnapshotForWrite.lean`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__GetIndex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.wp_proof
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF)
      (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.spec (GF := GF) (hG := hG) := by
  intro Mr sp sm al cs hcs
  wp_start as #Hs
  ihave #Hs0 := Hs
  iunfold walSnapAt at Hs
  icases Hs with ⟨%c, Hs, %Hc⟩
  obtain ⟨Hm, Hi, Ht, Hcs, -⟩ := Hc
  iunfold walSnapRoC at Hs
  icases Hs with ⟨%pi, %pt, %pc, %Hn, #Hpi, Hci, #Hpt, Hct, #Hpc, Hcc, -⟩
  ihave #Hci := recCell_of_eq_some pi Hi $$ Hci
  ihave #Hct := recCell_of_eq_some pt Ht $$ Hct
  ihave %Hcn := walCsOptRoC_null pc c.confState $$ Hcc
  ihave %Hin := typedPointsto_not_null pi _ _ $$ Hci
  ihave %Htn := typedPointsto_not_null pt _ _ $$ Hct
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hin
  wp_if_destruct
  · exact absurd rfl Htn
  wp_if_destruct
  · -- the conf state nil: the index is 0
    have hi : sm.Index' = W64 0 := by
      rcases hcs with h | h
      · exact h
      · have h0 := Hcn.1 rfl
        rw [h0] at Hcs
        exact absurd (h.symm.trans Hcs) (by decide)
    wp_apply (wp_GetIndex sp (sm.Index', sm.Term')) $$ []
    · iapply walSnapAt_idTerm
      iexact Hs0
    rw [hi]
    wp_auto
    iapply HΦ
    itrivial
  · iapply HΦ
    itrivial

/-- **`specOwned`** (2026-12-12, pbfrac): as `wp_proof`, on the owned fields, refolded at each return. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.wp_proofOwned
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned (GF := GF)
      (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwned (GF := GF) (hG := hG) := by
  intro Mr sp sm al cs hcs
  wp_start as Hs
  iunfold walSnapOwnAt at Hs
  icases Hs with ⟨%c, Hs, %Hc⟩
  have Hc0 := Hc
  obtain ⟨Hm, Hi, Ht, Hcs, -⟩ := Hc
  iunfold snapOwnAny at Hs
  icases Hs with ⟨%sc, %csc, Hs⟩
  iunfold snapOwnP at Hs
  icases Hs with ⟨%st, %pi, %pt, %pc, %us, %Hn, Hst, HI, #Hpi0, HT, #Hpt0, HC, Hcc, HU, HUs, Hsc, %Huf⟩
  ihave #Hci := recCell_of_eq_some pi Hi $$ Hpi0
  ihave #Hct := recCell_of_eq_some pt Ht $$ Hpt0
  ihave %Hcn := walCsOwnOpt_null pc c.confState csc $$ Hcc
  ihave %Hin := typedPointsto_not_null pi _ _ $$ Hci
  ihave %Htn := typedPointsto_not_null pt _ _ $$ Hct
  wp_auto
  wp_if_destruct
  · exact absurd rfl Hin
  wp_if_destruct
  · exact absurd rfl Htn
  wp_if_destruct
  · -- the conf state nil: the index is 0
    have hi : sm.Index' = W64 0 := by
      rcases hcs with h | h
      · exact h
      · have h0 := Hcn.1 rfl
        rw [h0] at Hcs
        exact absurd (h.symm.trans Hcs) (by decide)
    ihave Hown := (snapOwnP_fold sp c st _ _ _ us sc csc Hn Huf) $$ Hst HI Hpi0 HT Hpt0 HC Hcc HU HUs Hsc
    wp_apply (wp_GetIndex sp c) $$ [Hown] as Hown
    · iunfold snapOwnAny; iexists sc, csc; iexact Hown
    rw [Hi, Option.getD_some, hi]
    wp_auto
    iapply HΦ
    iunfold walSnapOwnAt
    iexists c
    iframe Hown
    ipureintro; exact Hc0
  · ihave Hown := (snapOwnP_fold sp c st _ _ _ us sc csc Hn Huf) $$ Hst HI Hpi0 HT Hpt0 HC Hcc HU HUs Hsc
    iapply HΦ
    iunfold walSnapOwnAt
    iexists c
    isplitl
    · iunfold snapOwnAny; iexists sc, csc; iexact Hown
    ipureintro; exact Hc0

end proof

end EtcdGrove
end Perennial
