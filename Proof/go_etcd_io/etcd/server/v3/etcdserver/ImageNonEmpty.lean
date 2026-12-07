/-
**An image's data is not empty** (bootstrap restart S5, 2026-12-03, G7 case 1; `notes/bootstrap-restart-s5.md`).
Lean-first (no Rocq counterpart).

The rest model starts with the `lease` bucket present (`restBootBk`, `restModel_lease`) and the live leases'
records keep it present (`restLeasesWith`), so the leased rest image `bkRestAtL` of any committed log has a
`lease` bucket, and `imageRestAt`'s data is never `∅`. For `bootstrap`'s restart this closes G7's first case:
`bootstrapBackend`'s post gives `bk.beExist' = false → D = ∅`, so on an image (`bootstrapCrashContract`'s
first case) the backend's file existed, which `Finalize`'s restart arm takes (no `beExist = false` arm needed).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

section pure
variable [GooseExts]

/-- The live leases' records keep the lease bucket present (as `SnapApplyPost`'s
`restLeasesWith_lease_isSome`, here without that module's imports). -/
theorem restLeasesWith_lease_isSome' (f : w64 → w64) (ids : List w64) (r : apply.RestM)
    (h : (r.bk.lookup mvcc.leaseName).isSome) :
    ((apply.restLeasesWith f ids r).bk.lookup mvcc.leaseName).isSome := by
  unfold apply.restLeasesWith
  induction ids generalizing r with
  | nil => exact h
  | cons id ids ih =>
    rw [List.foldl_cons]
    exact ih _ (by unfold apply.restGrantT; exact putIn_present _ _ _ _ _ h)

/-- **An image's data is not empty** (see the file header): its `lease` bucket is present. -/
theorem imageRestAt_ne_empty {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAt γk bootLog i L D) : D ≠ ∅ := by
  unfold imageRestAt bkRestAtL at h
  obtain ⟨-, -, f, -, hf⟩ := h
  intro hD
  have hmem : mvcc.leaseName ∈ mvcc.restBuckets := by
    unfold mvcc.restBuckets; exact List.mem_cons_self ..
  have hl := hf mvcc.leaseName hmem
  have hs := restLeasesWith_lease_isSome' f (kvTableOf γk.c0 γk.ch0 [] (claimMask γk.c0 L)).ids
    (restModel γk.c0 bootLog L) (by rw [restModel_lease]; rfl)
  rw [← hl, hD] at hs
  simp at hs

end pure

end EtcdGrove
end Perennial
