/-
**The restart's leases from an auth-on image** (the no-mode plan's N3, milestone 3d-i, 2026-11-29;
`notes/nomode-n3.md`): what the restart proof (`NewServer.wp_proofRG`, over `NewServer.specR`) takes of
the stopped member's image to start its lessor, stated at the KV fold's lease table (`kvLeases`) and
the auth-on image (`bkRestAtNAL`) in place of the auth-off table (`appliedTable`) and image
(`bkRestAtL`, `imageLeasesAt`): the image's lease bucket is the leased image at the fold's table
(`imageLeasesAtT_of_bkRestAtNAL`), whose records are one per lease of the table, each with remaining
TTL `0` and a TTL at least its grant's request (`imageLeasesOn_recs`, `imageLeasesAt_recs`'s
counterpart), the table having no id twice (`kvLeases_nodup`); and the keys of the fold's state are
attached only to the table's leases (`kvFold_keysLeasesLive`, for the lessor's items). Proof-only; the
leased restore's wiring into the restart proof is milestone 3d-ii. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRFacts

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open backend go_etcd_io.etcd.server.v3.storage

section pure
variable [GooseExts]

/-- The lease bucket is no auth bucket. -/
theorem lease_not_authBkt : ¬ auth.authBkts go!"lease" := by
  unfold auth.authBkts; decide

/-- **The fold's lease table has no id twice.** -/
theorem kvLeases_nodup (γk : KVNames) (L : List EntryModel) : (kvLeases γk L).ids.Nodup := by
  unfold kvLeases kvFold
  exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil

/-- **The auth-on image's lease bucket is the leased image at its table** (on a real backend, which
tracks every rest bucket; `imageLeasesAt_of_bkRestAtL`'s counterpart: the lease bucket is not an auth
bucket, so `bkRestAtNAL` fixes it). -/
theorem imageLeasesAtT_of_bkRestAtNAL (d : mvcc.KBReal) {γr : ReadNames} {T : LeaseTable}
    {A' : List EntryModel} {D : Data}
    (h : bkRestAtNAL γr.kv.lt.mt T γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A') D) :
    imageLeasesAtT γr T d.P D A' := by
  obtain ⟨f, hb, hf⟩ := h
  refine ⟨f, hb, ?_⟩
  rw [rbData_real_lookup d D go!"lease" (by decide), hf go!"lease" (by decide) lease_not_authBkt]

/-- **The fold's keys are attached only to its table's leases** (for the restarted lessor's items):
from a start log that attaches no key to a lease. -/
theorem kvFold_keysLeasesLive (γk : KVNames) (L : List EntryModel) (h0 : mvcc.LogNoLease γk.log0) :
    keysLeasesLive (kvFold γk L) := by
  unfold kvFold
  exact keysLeasesLive_kvRaftOfOn _ _ _ _ h0

end pure

section lemmas
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The records of the auth-on image's lease bucket** (`imageLeasesAt_recs` and `tableReq_le_recs`
at the fold's table): one per lease of the fold's table at the image's raft log, each with remaining
TTL `0` and a TTL at least its grant's request (what the lessor's `Recover` takes). -/
theorem imageLeasesOn_recs (d : mvcc.KBReal) {γr : ReadNames} {A' : List EntryModel} {D : Data}
    (h : bkRestAtNAL γr.kv.lt.mt (kvLeases γr.kv (γr.raft.pre ++ A')) γr.kv.c0 γr.raft.raft.boot
      (γr.raft.pre ++ A') D) :
    ∃ recs : List (w64 × w64 × w64),
      bktEnts (((rbData d.P D).lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧
      (recs.map (·.1)).Perm (kvLeases γr.kv (γr.raft.pre ++ A')).ids ∧
      (∀ x ∈ recs, x.2.2 = W64 0) ∧
      ∀ x ∈ recs, sint.Z (tableReq (kvLeases γr.kv (γr.raft.pre ++ A')) x.1) ≤ sint.Z x.2.1 := by
  have hn := kvLeases_nodup γr.kv (γr.raft.pre ++ A')
  obtain ⟨recs, hrecs, hperm, h0, hge, -⟩ := imageLeasesAtT_recs hn (imageLeasesAtT_of_bkRestAtNAL d h)
  exact ⟨recs, hrecs, hperm, h0, tableReq_le_recs _ recs hn hperm hge⟩

end lemmas

end EtcdGrove
end Perennial
