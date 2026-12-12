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

/-- **`specOwned`** (2026-12-12, pbfrac): as `wp_proof`, on the owned fields. -/
theorem go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.wp_proofOwned :
    go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned (GF := GF) (hG := hG) := by
  intro sp c
  wp_start as Hs
  iunfold snapOwnAny at Hs
  icases Hs with ⟨%sc, %csc, Hs⟩
  iunfold snapOwnP at Hs
  icases Hs with ⟨%st, %pi, %pt, %pc, %us, %Hn, Hst, HI, #Hci, HT, #Hct, HC, Hc, HU, HUs, Hsc, %Huf⟩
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
    iunfold snapOwnAny
    iexists sc, csc
    iapply (snapOwnP_fold sp c st _ pt pc us sc csc Hn Huf) $$ Hst HI Hci HT Hct HC Hc HU HUs Hsc
  · obtain ⟨i, hc⟩ := Option.ne_none_iff_exists'.mp (fun h => hpi (Hpn.2 h))
    ihave #Hci' := recCell_of_eq_some pi hc $$ Hci
    simp only [decide_eq_false hpi]
    wp_auto
    have hv : c.index.getD (W64 0) = i := by rw [hc]; rfl
    rw [hv]
    iapply HΦ
    iunfold snapOwnAny
    iexists sc, csc
    iapply (snapOwnP_fold sp c st pi pt pc us sc csc Hn Huf) $$ Hst HI Hci HT Hct HC Hc HU HUs Hsc

end proof

end EtcdGrove
end Perennial
