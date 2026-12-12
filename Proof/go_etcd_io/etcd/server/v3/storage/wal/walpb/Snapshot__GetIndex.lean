/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__GetIndex.lean`.
-/
module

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

theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proof :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec (GF := GF) (hG := hG) := by
  intro sp s
  wp_start as Hs
  iunfold walSnapIdTerm at Hs
  icases Hs with ⟨%c, Hs, %hs⟩
  iunfold walSnapRoC at Hs
  icases Hs with ⟨%pi, %pt, %pc, %Hn, #Hi, Hci, -⟩
  wp_auto
  simp only [decide_eq_false Hn]
  wp_auto
  have hs1 : s.1 = c.index.getD (W64 0) := by rw [← hs]; rfl
  rcases hci : c.index with _ | i
  · rw [hci] at hs1
    iunfold recCell at Hci
    icases Hci with %Hpi
    subst Hpi
    wp_auto
    rw [hs1]; simp only [Option.getD_none, Option.getD_some]
    iapply HΦ
    ipureintro; trivial
  · rw [hci] at hs1
    iunfold recCell at Hci
    ihave %Hn' := typedPointsto_not_null pi _ _ $$ Hci
    simp only [decide_eq_false Hn']
    wp_auto
    rw [hs1]; simp only [Option.getD_none, Option.getD_some]
    iapply HΦ
    ipureintro; trivial

/-- **`specOwnedAt`** (2026-12-12, pinsnap; until then `specOwned`'s proof, pbfrac): as `wp_proof`, on the owned
fields, the conf state pointer pinned. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proofOwnedAt :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt (GF := GF) (hG := hG) := by
  intro pc sp c
  wp_start as Hs
  iunfold snapOwnAnyAt at Hs
  icases Hs with ⟨%sc, %csc, Hs⟩
  iunfold snapOwnPin at Hs
  icases Hs with ⟨%st, %pi, %pt, %us, %Hn, Hst, HI, #Hci, HT, #Hct, HC, Hc, HU, HUs, Hsc, %Huf⟩
  wp_auto
  simp only [decide_eq_false Hn]
  wp_auto
  ihave %Hpn := recCell_null pi c.index $$ Hci
  by_cases hpi : pi = null
  · have hc : c.index = none := Hpn.1 hpi
    subst hpi
    wp_auto
    have hv : c.index.getD (W64 0) = W64 0 := by rw [hc]; rfl
    rw [hv]
    iapply HΦ
    iunfold snapOwnAnyAt
    iexists sc, csc
    iapply (snapOwnPin_fold sp c st _ pt pc us sc csc Hn Huf) $$ Hst HI Hci HT Hct HC Hc HU HUs Hsc
  · obtain ⟨i, hc⟩ := Option.ne_none_iff_exists'.mp (fun h => hpi (Hpn.2 h))
    ihave #Hci' := recCell_of_eq_some pi hc $$ Hci
    simp only [decide_eq_false hpi]
    wp_auto
    have hv : c.index.getD (W64 0) = i := by rw [hc]; rfl
    rw [hv]
    iapply HΦ
    iunfold snapOwnAnyAt
    iexists sc, csc
    iapply (snapOwnPin_fold sp c st pi pt pc us sc csc Hn Huf) $$ Hst HI Hci HT Hct HC Hc HU HUs Hsc


/-- **On an owned snapshot** (`specOwned`, 2026-12-12, pbfrac): `specOwnedAt` at the snapshot's conf state
pointer (`snapOwnAny_pin`). -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proofOwned :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned (GF := GF) (hG := hG) := by
  intro sp c
  wp_start_folded as Hs
  ihave ⟨%pc, Hs⟩ := (snapOwnAny_pin sp c).1 $$ Hs
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proofOwnedAt pc sp c) $$ [$Hs] as Hs
  iapply HΦ
  iapply (snapOwnAny_pin sp c).2
  iexists pc
  iexact Hs

end proof

end EtcdGrove
end Perennial
