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

/-- **`specOwnedAt`** (2026-12-12, pinsnap; until then `specOwned`'s proof, pbfrac): as `wp_proof`, on the owned
fields, the conf state pointer pinned, refolded at each return. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.wp_proofOwnedAt
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt (GF := GF)
      (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwnedAt (GF := GF) (hG := hG) := by
  intro Mr pc sp sm al cs hcs
  wp_start as Hs
  iunfold walSnapOwnAtP at Hs
  icases Hs with ⟨%c, Hs, %Hc⟩
  have Hc0 := Hc
  obtain ⟨Hm, Hi, Ht, Hcs, -⟩ := Hc
  iunfold snapOwnAnyAt at Hs
  icases Hs with ⟨%sc, %csc, Hs⟩
  iunfold snapOwnPin at Hs
  icases Hs with ⟨%st, %pi, %pt, %us, %Hn, Hst, HI, #Hpi0, HT, #Hpt0, HC, Hcc, HU, HUs, Hsc, %Huf⟩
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
    ihave Hown := (snapOwnPin_fold sp c st _ _ _ us sc csc Hn Huf) $$ Hst HI Hpi0 HT Hpt0 HC Hcc HU HUs Hsc
    wp_apply (wp_GetIndex _ sp c) $$ [Hown] as Hown
    · iunfold snapOwnAnyAt; iexists sc, csc; iexact Hown
    rw [Hi, Option.getD_some, hi]
    wp_auto
    iapply HΦ
    iunfold walSnapOwnAtP
    iexists c
    iframe Hown
    ipureintro; exact Hc0
  · ihave Hown := (snapOwnPin_fold sp c st _ _ _ us sc csc Hn Huf) $$ Hst HI Hpi0 HT Hpt0 HC Hcc HU HUs Hsc
    iapply HΦ
    iunfold walSnapOwnAtP
    iexists c
    isplitl
    · iunfold snapOwnAnyAt; iexists sc, csc; iexact Hown
    ipureintro; exact Hc0


/-- **`specOwned`** (2026-12-12, pbfrac): `specOwnedAt` at the snapshot's conf state pointer (`walSnapOwnAt_pin`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.wp_proofOwned
    (wp_GetIndex : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt (GF := GF)
      (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwned (GF := GF) (hG := hG) := by
  intro Mr sp sm al cs hcs
  wp_start_folded as Hs
  ihave ⟨%pc, Hs⟩ := (walSnapOwnAt_pin Mr sp sm al cs).1 $$ Hs
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.wp_proofOwnedAt wp_GetIndex
    Mr pc sp sm al cs hcs) $$ [$Hs] as Hs
  iapply HΦ
  iapply (walSnapOwnAt_pin Mr sp sm al cs).2
  iexists pc
  iexact Hs

end proof

end EtcdGrove
end Perennial
