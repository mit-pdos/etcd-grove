/-
**The image's membership buckets are the rest model's** (F12 (A4), 2026-12-10; ledger "`bootClusterImageR.spec` ties no
log to the boot log", `notes/axiom-review/bootclusterimager-log-tie.md`): the pure transfer from the rest model's
buckets to a backend image's tracked membership buckets, for the proof of `bootClusterImageR.spec`. `imageRestAt`'s
`bkRestAtNAL` makes the image's `members`, `members_removed` and `cluster` buckets the rest model's (the lease bucket
aside), and `Finalize`'s `MustCreateBackendBuckets` (`schema.withMemBkts`) keeps a tracked present bucket. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts]

/-- A membership bucket of the image, read as `memBucketsOk` reads it (`getD ∅`), is the rest model's. -/
theorem image_memBkt {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel} {D : backend.Data}
    (P : backend.BParams) (himg : imageRestAt γk boot i L D) (n : GoString)
    (hn : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") (hRB : P.RB n = true) :
    ((schema.withMemBkts (backend.rbData P D)).lookup n).getD ∅ =
      ((restModel γk.c0 boot L).bk.lookup n).getD ∅ := by
  obtain ⟨-, -, ⟨f, -, hf⟩, -⟩ := himg
  rw [schema.withMemBkts_lookup, if_pos hn, Option.getD_some]
  unfold backend.bktOf
  rw [backend.rbData_lookup, if_pos hRB]
  have hrest : n ∈ mvcc.restBuckets := by
    rcases hn with rfl | rfl | rfl <;> simp [mvcc.restBuckets]
  have hau : ¬ auth.authBkts n := by
    rcases hn with rfl | rfl | rfl <;> (unfold auth.authBkts; decide)
  have hl : mvcc.leaseName ≠ n := by
    rcases hn with rfl | rfl | rfl <;> decide
  rw [hf n hrest hau, restLeasesWith_lookup_other _ _ _ _ hl]

/-- **The image's tracked membership buckets hold an image of the rest model's members** when the rest model's own
buckets do: `imageRestAt` makes the three buckets the model's, and `withMemBkts` keeps them. -/
theorem image_clusterImageOk {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAt γk boot i L D)
    (hRBm : P.RB go!"members" = true) (hRBr : P.RB go!"members_removed" = true)
    (hRBc : P.RB go!"cluster" = true)
    (hok : membership.clusterImageOk (restModel γk.c0 boot L).bk (restModel γk.c0 boot L).mem) :
    membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) (restModel γk.c0 boot L).mem := by
  unfold membership.clusterImageOk membership.memBucketsOk at hok ⊢
  rw [image_memBkt P himg _ (by simp) hRBm, image_memBkt P himg _ (by simp) hRBr,
    image_memBkt P himg _ (by simp) hRBc]
  exact hok

end lemmas

end EtcdGrove
end Perennial
