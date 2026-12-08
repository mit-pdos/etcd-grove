/-
**`bootstrap`'s `haveWAL` branch: the image's pure facts the core uses** (bootstrap restart S5, 2026-12-03, ninth
session; GitHub #34's restart plan, `notes/bootstrap-restart-s5.md`, the ninth session's Handoff). Lean-first; defs.

- `imageRestAt_withMemBkts`: an image has its three membership buckets (`restBootBk` has them, `restModel_present`,
  and the live leases' records touch only `lease`), so `Finalize`'s data `bootGo.withMemBkts D` is `D` (step 20);
- `imageRestAt_metaIs`: the image's meta keys at its index `i` and stored term (`bootstrapBackend`'s `metaIs D m0`,
  step 12);
- `membersDecode_rbData_of_image`, `rbData_members_of_image`: the tracked buckets of the image decode and hold its
  `members` bucket (`buildConfStateFromV3store`'s premise and `v3ConfStateIs_of_keys`', steps 23 and 27);
- `dataDir_len_of_walDir`: the data directory is shorter than `2^60` when its WAL directory fits (`MemberDir()`,
  `SnapDir()` and `bootstrapBackend`'s premise; the crash contract has the data directory only through `onFs`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageNonEmpty
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFinalizeR
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayout

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- The live leases' records keep every present bucket present (`restLeasesWith_lease_isSome'` at any bucket). -/
theorem restLeasesWith_present (f : w64 → w64) (ids : List w64) (r : apply.RestM) (n : GoString)
    (h : (r.bk.lookup n).isSome) : ((apply.restLeasesWith f ids r).bk.lookup n).isSome := by
  unfold apply.restLeasesWith
  induction ids generalizing r with
  | nil => exact h
  | cons id ids ih =>
    rw [List.foldl_cons]
    exact ih _ (by unfold apply.restGrantT; exact putIn_present _ _ _ _ _ h)

/-- **An image holds the rest model's buckets** (each of `restBootBk`'s names present). -/
theorem imageRestAt_present {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAt γk bootLog i L D) (n : GoString) (hn : n ∈ mvcc.restBuckets)
    (hna : ¬ auth.authBkts n)
    (h0 : ((restBoot bootLog).bk.lookup n).isSome) : D.lookup n ≠ none := by
  obtain ⟨f, -, hf⟩ := imageRestAt_rest h
  rw [hf n hn hna]
  have := restLeasesWith_present f (kvLeases γk (claimMask γk.c0 L)).ids (restModel γk.c0 bootLog L) n
    (restModel_present γk.c0 bootLog L n h0)
  intro hc; rw [hc] at this; simp at this

/-- **`Finalize`'s data of an image is the image's** (its three membership buckets present). -/
theorem imageRestAt_withMemBkts {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAt γk bootLog i L D) : bootGo.withMemBkts D = D :=
  bootGo.withMemBkts_of_present D
    (imageRestAt_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))
    (imageRestAt_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))
    (imageRestAt_present h _ (by simp [mvcc.restBuckets]) (by unfold auth.authBkts; decide)
      (by simp [restBoot, restBootBk]))

/-- **The image's meta keys**: the consistent index `i` and the stored raft term. -/
theorem imageRestAt_metaIs {γk : KVNames} {bootLog : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (h : imageRestAt γk bootLog i L D) : metaIs D (i, metaTermOf D) := by
  obtain ⟨hci, ⟨t, ht⟩, -⟩ := h
  have hm : metaIs D (i, t) := ⟨hci, ht⟩
  rw [metaTermOf_of_metaIs hm]
  exact hm

/-- **The tracked buckets of an image decode** (`buildConfStateFromV3store`'s premise). -/
theorem membersDecode_rbData_of_image (d : mvcc.KBReal) {γk : KVNames} {bootLog : List EntryM} {i : w64}
    {L : List EntryModel} {D : backend.Data} (h : imageRestAt γk bootLog i L D) :
    membership.membersDecode (backend.rbData d.P D) :=
  membersDecode_of_image γk bootLog i L D (backend.rbData d.P D) h (fun n hn => by
    rcases hn with rfl | rfl
    · exact rbData_real_lookup d D _ (by simp [mvcc.restBuckets])
    · exact rbData_real_lookup d D _ (by simp [mvcc.restBuckets]))

/-- **The tracked buckets hold the data's `members` bucket** (`v3ConfStateIs_of_keys`' premise). -/
theorem rbData_members (d : mvcc.KBReal) (D : backend.Data) :
    (D.lookup go!"members").getD ∅ = ((backend.rbData d.P D).lookup go!"members").getD ∅ := by
  rw [rbData_real_lookup d D _ (by simp [mvcc.restBuckets])]

end pure

/-- **The data directory is shorter than `2^60` when its WAL directory fits** (`srvWalDirOf dd` is `dd` with its first
`dataBase.length` bytes replaced by `walBase` and `/wal` appended: two bytes longer at most). -/
theorem dataDir_len_of_walDir {dd wd : GoString} (hw : wd = srvWalDirOf dd) (hf : Fs.DirFits wd) :
    dd.length < 2 ^ 60 := by
  have h1 := hf.1
  subst hw
  simp only [srvWalDirOf, walAreaOf, walBase, dataBase, List.length_append, List.length_drop] at h1
  have : (go!"/tmp/etcd-grove-wal" : GoString).length = 19 := by decide
  have : (go!"/tmp/etcd-grove-data" : GoString).length = 20 := by decide
  have : (go!"/wal" : GoString).length = 4 := by decide
  omega

end EtcdGrove
end Perennial
