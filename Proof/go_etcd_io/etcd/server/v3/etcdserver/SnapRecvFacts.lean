/-
**The image facts of a received snapshot** (D22, stage J7, 2026-10-26; `notes/snapshot-sj-plan.md`,
J7 and J0 decision 9): what `applySnapshot.specSnapM`'s pure premises about the snapshot's image
(`EtcdServer__applySnapshot.lean`) follow from, on the receiver's side: the image's certificate
`srvImage γ i D` (what the snapshot message carries, `srvNet`'s `img`), the apply thread's KV ghost
state (`kvApplied`) and rest buckets (`srvRest`), the server's KV invariants (`srvKVInvs`: the
workload facts of the committed log) and its cluster (`isRaftCluster`). Lemmas, outside the
spec/proof discipline (no code). Lean-first (no Rocq counterpart).

* `snapRecv_image`: from those, a committed log `A'` extending the applied `A` with
  `uint.Z i = |A'|`, with `SnapImageFacts`: `specSnapM`'s `hlease`, `halarm`, `hauthb`, `hmemb`,
  `himg` (through `membership.clusterImageOk_restModel_holds`, an axiom until 2026-12-05) and `hA'` at
  `memI := (restModel …).mem`, the image's stored index (`∃ t, metaIs D (i, t)`: `hmeta` at
  `tI := t`), the image's state reachable and its history short (`imageStOk`, the sender's
  writer's facts); mvcc's image `mvccImage` of the model's history at `A'` and that compaction
  revision's permit `E.Cp` (what `applySnapshot` opens the snapshot's backend with and restores the
  store over: `dbImageA_open.law`, `restoreArgs.law`).
* `snapRecv_kv_jump`: the apply thread's KV ghost state moved to `A'` (`kv_cert_jump`);
  `kvApplied_of_jump` re-forms `kvApplied` at `A'` for the restored state (chain the start's,
  `alarmChain false false false`).

(Strict M1, 2026-11-06: over the restated `dbImage`, mvcc's `mvccImage` in place of `imageAt`'s key
image, the restored log's tail `R`, `restoreLogOk`, the receipt `restoreRcptM` and the permits
`crevPermAt` (mvcc's internals); the length bound of the jump is the certificate's.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelRestore
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest


@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-! ## The rest model's buckets (pure) -/

/-- A put keeps a bucket present. -/
theorem putIn_isSome (r : apply.RestM) (n k v n' : GoString) (h : (r.bk.lookup n').isSome) :
    ((r.putIn n k v).bk.lookup n').isSome := by
  by_cases e : n = n'
  · subst e; simp [apply.RestM.putIn]
  · rw [putIn_other _ _ _ _ _ e]; exact h

/-- A delete keeps a bucket present. -/
theorem delIn_isSome (r : apply.RestM) (n k n' : GoString) (h : (r.bk.lookup n').isSome) :
    ((r.delIn n k).bk.lookup n').isSome := by
  by_cases e : n = n'
  · subst e; simp [apply.RestM.delIn]
  · rw [delIn_other _ _ _ _ e]; exact h

/-- **An entry keeps every present bucket present.** -/
theorem restEntry_isSome [GooseExts] (c0 : w64) (m : EntryModel) (r : apply.RestM) (n : GoString)
    (h : (r.bk.lookup n).isSome) : ((restEntry c0 m r).bk.lookup n).isSome := by
  have hsv : ∀ v3 s (r' : apply.RestM), (r'.bk.lookup n).isSome →
      ((apply.restSetVersion v3 s r').bk.lookup n).isSome := by
    intro v3 s r' h'; unfold apply.restSetVersion; split
    · exact putIn_isSome _ _ _ _ _ h'
    · exact h'
  have hua : ∀ v3 a (r' : apply.RestM), (r'.bk.lookup n).isSome →
      ((apply.restUpdateAttrs v3 a r').bk.lookup n).isSome := by
    intro v3 a r' h'; unfold apply.restUpdateAttrs; split
    · exact h'
    · split
      · exact putIn_isSome _ _ _ _ _ h'
      · exact h'
  have hra : ∀ rq v3 (r' : apply.RestM), (r'.bk.lookup n).isSome →
      ((apply.restAfter rq v3 r').bk.lookup n).isSome := by
    intro rq v3 r' h'; unfold apply.restAfter; split
    · exact hsv _ _ _ h'
    · split
      · exact hua _ _ _ h'
      · exact h'
  have hcc : ∀ v3 cc (r' : apply.RestM), (r'.bk.lookup n).isSome →
      ((ccRest v3 cc r').bk.lookup n).isSome := by
    intro v3 cc r' h'; unfold ccRest; split
    · split
      · exact putIn_isSome _ _ _ _ _ h'
      · split
        · exact putIn_isSome _ _ _ _ _ (delIn_isSome _ _ _ _ h')
        · exact h'
    · exact h'
  unfold restEntry
  split
  · split
    · exact h
    · split
      · exact hra _ _ _ h
      · exact h
  · split
    · exact hcc _ _ _ h
    · exact h

/-- The model keeps every bucket present at the start present. -/
theorem restModel_isSome [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel)
    (n : GoString) (h : ((restBoot bootLog).bk.lookup n).isSome) :
    ((restModel c0 bootLog L).bk.lookup n).isSome := by
  unfold restModel
  generalize restBoot bootLog = r0 at h
  induction L generalizing r0 with
  | nil => exact h
  | cons m L ih => rw [List.foldl_cons]; exact ih _ (restEntry_isSome _ _ _ _ h)

/-- The model has no bucket but the rest buckets. -/
theorem restModel_bk_none [GooseExts] (c0 : w64) (bootLog : List EntryM) (L : List EntryModel)
    (n : GoString) (hn : n ∉ mvcc.restBuckets) : (restModel c0 bootLog L).bk.lookup n = none := by
  have h1 : go!"members" ≠ n := fun e => hn (e ▸ by decide)
  have h2 : go!"cluster" ≠ n := fun e => hn (e ▸ by decide)
  have h3 : go!"members_removed" ≠ n := fun e => hn (e ▸ by decide)
  rw [restModel_keep _ _ _ _ h1 h2 h3]
  simp only [mvcc.restBuckets, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hn
  simp [restBoot, restBootBk, Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4, Ne.symm e5,
    Ne.symm e6, Ne.symm e7, Ne.symm e8]

/-! ## An image's buckets (pure) -/

/-- `bkRestAt_boot` (`InvImage.lean`) without its section's instances. -/
theorem bkRestAt_boot' [GooseExts] {c0 : w64} {bootLog : List EntryM} {L : List EntryModel}
    {D : backend.Data} (h : bkRestAt c0 bootLog L D) :
    D.lookup go!"lease" = some ∅ ∧ D.lookup go!"alarm" = some ∅ ∧
      D.lookup go!"auth" = some authBoot ∧ D.lookup go!"authUsers" = some ∅ ∧
      D.lookup go!"authRoles" = some ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [h _ (by decide), bkRestOf, restModel_keep _ _ _ _ (by decide) (by decide) (by decide)]
     simp [restBoot, restBootBk])

/-- **The rest model at an image's log is the image's tracked buckets** with the lessor's and the
alarm store's emptied (`specSnapM`'s `hA'`, first half): the real instance tracks exactly the rest
buckets, which the image holds at the model's values (`bkRestAt`), the lease and alarm buckets
empty already. -/
theorem restModel_bk_of_bkRestAt [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data} (h : bkRestAt c0 bootLog L D) :
    (restModel c0 bootLog L).bk =
      <[go!"alarm" := ∅]> (<[go!"lease" := ∅]> (backend.rbData d.P D)) := by
  obtain ⟨hl, ha, -, -, -⟩ := bkRestAt_boot' h
  apply GMap.ext
  intro n
  by_cases hn : n ∈ mvcc.restBuckets
  · have e1 : (restModel c0 bootLog L).bk.lookup n = D.lookup n := by rw [h n hn, bkRestOf]
    rw [e1, GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff, rbData_real_lookup d D n hn]
    split
    · next he => subst he; exact ha
    · split
      · next he => subst he; exact hl
      · rfl
  · rw [restModel_bk_none _ _ _ _ hn, GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff,
      backend.rbData_lookup]
    have hrb : d.P.RB n = false := by
      show decide (n ∈ mvcc.restBuckets) = false; simpa using hn
    have ha' : go!"alarm" ≠ n := fun e => hn (e ▸ by decide)
    have hl' : go!"lease" ≠ n := fun e => hn (e ▸ by decide)
    simp [ha', hl', hrb]

/-- **An image's lease, alarm and auth buckets are the boot state's** (`specSnapM`'s `hlease`,
`halarm`, `hauthb`). -/
theorem image_bootBuckets [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data} (h : bkRestAt c0 bootLog L D) :
    ((backend.rbData d.P D).lookup go!"lease").getD ∅ = ∅ ∧
    ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅ ∧
    (((backend.rbData d.P D).lookup go!"auth").getD ∅ = authBoot ∧
      ((backend.rbData d.P D).lookup go!"authUsers").getD ∅ = ∅ ∧
      ((backend.rbData d.P D).lookup go!"authRoles").getD ∅ = ∅) := by
  obtain ⟨hl, ha, hau, hu, hr⟩ := bkRestAt_boot' h
  rw [rbData_real_lookup d D go!"lease" (by decide), rbData_real_lookup d D go!"alarm" (by decide),
    rbData_real_lookup d D go!"auth" (by decide), rbData_real_lookup d D go!"authUsers" (by decide),
    rbData_real_lookup d D go!"authRoles" (by decide), hl, ha, hau, hu, hr]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **An image's membership buckets are present** (`specSnapM`'s `hmemb`): the start's, kept by
every entry. -/
theorem image_membBuckets [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data} (h : bkRestAt c0 bootLog L D) :
    ((backend.rbData d.P D).lookup go!"members").isSome ∧
    ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
    ((backend.rbData d.P D).lookup go!"cluster").isSome := by
  rw [rbData_real_lookup d D go!"members" (by decide),
    rbData_real_lookup d D go!"members_removed" (by decide),
    rbData_real_lookup d D go!"cluster" (by decide), h go!"members" (by decide),
    h go!"members_removed" (by decide), h go!"cluster" (by decide)]
  simp only [bkRestOf]
  refine ⟨restModel_isSome _ _ _ _ ?_, restModel_isSome _ _ _ _ ?_, restModel_isSome _ _ _ _ ?_⟩ <;>
    simp [restBoot, restBootBk]

/-- **The image's membership buckets are the model's** (for `specSnapM`'s `himg`): `clusterImageOk`
reads only the three membership buckets, which the image holds at the model's values. -/
theorem clusterImageOk_of_bkRestAt [GooseExts] (d : mvcc.KBReal) (mem : GMap w64 apply.MemberM)
    {c0 : w64} {bootLog : List EntryM} {L : List EntryModel} {D : backend.Data}
    (h : bkRestAt c0 bootLog L D)
    (hc : membership.clusterImageOk (restModel c0 bootLog L).bk mem) :
    membership.clusterImageOk (backend.rbData d.P D) mem := by
  unfold membership.clusterImageOk at hc ⊢
  rw [rbData_real_lookup d D go!"members" (by decide),
    rbData_real_lookup d D go!"members_removed" (by decide),
    rbData_real_lookup d D go!"cluster" (by decide), h go!"members" (by decide),
    h go!"members_removed" (by decide), h go!"cluster" (by decide)]
  exact hc

/-! ### A leased image's other buckets (the lease-expiry plan's S2–S4 Probe, 2026-11-05) -/

/-- **A leased image's buckets other than `lease` are the plain image's** (`bkRestAtL`'s records
are all in `lease`, `restLeasesWith_lookup_other`). -/
theorem bkRestAtL_other [GooseExts] {γk : KVNames} {bootLog : List EntryM} {L : List EntryModel}
    {D : backend.Data} (h : bkRestAtL γk bootLog L D) :
    ∀ n ∈ mvcc.restBuckets, n ≠ go!"lease" → D.lookup n = bkRestOf γk.c0 bootLog L n := by
  obtain ⟨f, -, hf⟩ := h
  intro n hn hne
  rw [hf n hn, restLeasesWith_lookup_other _ _ _ _ (fun e => hne (by rw [← e]; rfl))]
  rfl

/-- `restModel_bk_of_bkRestAt` for an image that is the model's but for its `lease` bucket. -/
theorem restModel_bk_of_NL [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data}
    (h : ∀ n ∈ mvcc.restBuckets, n ≠ go!"lease" → D.lookup n = bkRestOf c0 bootLog L n) :
    (restModel c0 bootLog L).bk =
      <[go!"alarm" := ∅]> (<[go!"lease" := ∅]> (backend.rbData d.P D)) := by
  apply GMap.ext
  intro n
  by_cases hn : n ∈ mvcc.restBuckets
  · rw [GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff]
    split
    · next he =>
      subst he
      rw [restModel_keep _ _ _ _ (by decide) (by decide) (by decide)]
      simp [restBoot, restBootBk]
    · split
      · next he =>
        subst he
        rw [restModel_keep _ _ _ _ (by decide) (by decide) (by decide)]
        simp [restBoot, restBootBk]
      · next _ hne =>
        rw [rbData_real_lookup d D n hn, h n hn (fun e => hne e.symm), bkRestOf]
  · rw [restModel_bk_none _ _ _ _ hn, GMap.lookup_insert_eq_iff, GMap.lookup_insert_eq_iff,
      backend.rbData_lookup]
    have hrb : d.P.RB n = false := by
      show decide (n ∈ mvcc.restBuckets) = false; simpa using hn
    have ha' : go!"alarm" ≠ n := fun e => hn (e ▸ by decide)
    have hl' : go!"lease" ≠ n := fun e => hn (e ▸ by decide)
    simp [ha', hl', hrb]

/-- `image_bootBuckets`'s alarm and auth buckets, for an image that is the model's but for its
`lease` bucket. -/
theorem image_bootBucketsNL [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data}
    (h : ∀ n ∈ mvcc.restBuckets, n ≠ go!"lease" → D.lookup n = bkRestOf c0 bootLog L n) :
    ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅ ∧
    (((backend.rbData d.P D).lookup go!"auth").getD ∅ = authBoot ∧
      ((backend.rbData d.P D).lookup go!"authUsers").getD ∅ = ∅ ∧
      ((backend.rbData d.P D).lookup go!"authRoles").getD ∅ = ∅) := by
  have hb : ∀ n, n ∈ mvcc.restBuckets → n ≠ go!"lease" → go!"members" ≠ n → go!"cluster" ≠ n →
      go!"members_removed" ≠ n →
      (backend.rbData d.P D).lookup n = (restBoot bootLog).bk.lookup n := by
    intro n hn hne h1 h2 h3
    rw [rbData_real_lookup d D n hn, h n hn hne, bkRestOf, restModel_keep _ _ _ _ h1 h2 h3]
  rw [hb go!"alarm" (by decide) (by decide) (by decide) (by decide) (by decide),
    hb go!"auth" (by decide) (by decide) (by decide) (by decide) (by decide),
    hb go!"authUsers" (by decide) (by decide) (by decide) (by decide) (by decide),
    hb go!"authRoles" (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp [restBoot, restBootBk]

/-- `image_membBuckets` for an image that is the model's but for its `lease` bucket. -/
theorem image_membBucketsNL [GooseExts] (d : mvcc.KBReal) {c0 : w64} {bootLog : List EntryM}
    {L : List EntryModel} {D : backend.Data}
    (h : ∀ n ∈ mvcc.restBuckets, n ≠ go!"lease" → D.lookup n = bkRestOf c0 bootLog L n) :
    ((backend.rbData d.P D).lookup go!"members").isSome ∧
    ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
    ((backend.rbData d.P D).lookup go!"cluster").isSome := by
  rw [rbData_real_lookup d D go!"members" (by decide),
    rbData_real_lookup d D go!"members_removed" (by decide),
    rbData_real_lookup d D go!"cluster" (by decide), h go!"members" (by decide) (by decide),
    h go!"members_removed" (by decide) (by decide), h go!"cluster" (by decide) (by decide)]
  simp only [bkRestOf]
  refine ⟨restModel_isSome _ _ _ _ ?_, restModel_isSome _ _ _ _ ?_, restModel_isSome _ _ _ _ ?_⟩ <;>
    simp [restBoot, restBootBk]

/-- `clusterImageOk_of_bkRestAt` for an image that is the model's but for its `lease` bucket. -/
theorem clusterImageOk_of_NL [GooseExts] (d : mvcc.KBReal) (mem : GMap w64 apply.MemberM)
    {c0 : w64} {bootLog : List EntryM} {L : List EntryModel} {D : backend.Data}
    (h : ∀ n ∈ mvcc.restBuckets, n ≠ go!"lease" → D.lookup n = bkRestOf c0 bootLog L n)
    (hc : membership.clusterImageOk (restModel c0 bootLog L).bk mem) :
    membership.clusterImageOk (backend.rbData d.P D) mem := by
  unfold membership.clusterImageOk at hc ⊢
  rw [rbData_real_lookup d D go!"members" (by decide),
    rbData_real_lookup d D go!"members_removed" (by decide),
    rbData_real_lookup d D go!"cluster" (by decide), h go!"members" (by decide) (by decide),
    h go!"members_removed" (by decide) (by decide), h go!"cluster" (by decide) (by decide)]
  exact hc

/-! ## The restored log (pure) -/

/-- **The facts `specSnapM` takes of the image** `D` at the index `i` for the receiver's names `γr`
and real backend `d`, the applied raft log `A`, the image's committed log `A'` (after the fresh
start's index `0`), the members `memI` the membership buckets decode to (see the file header). Each
field is the premise of `specSnapM` of the same name. (Strict M1, 2026-11-06: the store's facts of
the image are mvcc's `mvccImage` and the certificate's `imageStOk`, beside these; until then the
restored log's tail `R`, its key image `keyImageM` at the records `r`, `restoreLogOk`.) -/
structure SnapImageFacts [GooseExts] (γr : ReadNames) (d : mvcc.KBReal) (D : backend.Data) (cl : Loc)
    (i : w64) (A A' : List EntryModel) (memI : GMap w64 apply.MemberM) : Prop where
  /-- the image's log extends the applied one -/
  pre : A <+: A'
  /-- the image's log ends at its index -/
  len : uint.Z i = A'.length
  /-- the image's state reachable, its history short (the sender's writer's facts) -/
  hst : imageStOk (kvModel γr.kv A') (crevOf γr.kv A')
  /-- a key the image's history attaches to a lease attaches it to a live lease of the auth-off table (#90,
  ledger 2026-12-08, "real auth-off leased transactions": `keysLeasesLive_kvRaftOfOn`; until then no key had a
  lease, strict M1's, kept by R4, 2026-11-07; the lessor's records are `hlease`'s) -/
  nolease : ∀ (k : GoString) (id : w64), mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id →
    id ∈ (appliedTable γr A').ids
  /-- the image's stored index is `i`, its stored term some term (`specSnapM`'s `hmeta` at
  `tI := t`, D22 J7b) -/
  hmetaI : ∃ t : w64, metaIs D (i, t)
  /-- (the lease-expiry plan's S2–S4, 2026-11-05: until then the bucket empty) the image's lease
  bucket the records of its log's live leases -/
  hlease : imageLeasesAt γr d.P D A'
  halarm : ((backend.rbData d.P D).lookup go!"alarm").getD ∅ = ∅
  hauthb : ((backend.rbData d.P D).lookup go!"auth").getD ∅ = authBoot ∧
    ((backend.rbData d.P D).lookup go!"authUsers").getD ∅ = ∅ ∧
    ((backend.rbData d.P D).lookup go!"authRoles").getD ∅ = ∅
  hmemb : ((backend.rbData d.P D).lookup go!"members").isSome ∧
    ((backend.rbData d.P D).lookup go!"members_removed").isSome ∧
    ((backend.rbData d.P D).lookup go!"cluster").isSome
  himg : membership.clusterImageOk (backend.rbData d.P D) memI
  hA' : (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).bk =
      <[go!"alarm" := ∅]> (<[go!"lease" := ∅]> (backend.rbData d.P D)) ∧
    (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (Sweep repairs 1, S4) **A request of a good shape is one `Recover` accepts** (`rqShape`'s `rqOk`
at the empty log, where the two kinds' size clauses are `True`). -/
theorem clusterVer_of_rqShape (lm : lease.Mode) (rq : apply.IRRModel) (hs : rqShape lm rq) :
    (∀ v, rq.clusterVersionSet = some v → apply.semverValid v ∧ apply.semverAtMostServer v) ∧
      apply.dispatchKind rq ≠ .downgradeInfoSet := by
  constructor
  · intro v hv
    have hk : apply.dispatchKind rq = .clusterVersionSet := by simp [apply.dispatchKind, hv]
    have h := hs.2 [] (by simp only [rqSmall, hk])
    simp only [apply.rqOk, hk] at h
    exact h v hv
  · intro hk
    have h := hs.2 [] (by simp only [rqSmall, hk])
    simp only [apply.rqOk, hk] at h

/-- (Sweep repairs 1, S4) **An entry of a good shape has cluster requests `Recover` accepts.** -/
theorem clusterVerEntryOk_of_entryShape (lm : lease.Mode) (m : EntryModel) (h : entryShape lm m) :
    clusterVerEntryOk m := by
  intro ht hd rq hdec
  rcases h.1 ht with h0 | ⟨rq', hd', -, hs⟩
  · exact absurd h0 hd
  rw [hdec] at hd'
  cases hd'
  exact clusterVer_of_rqShape lm rq hs

/-- (Sweep repairs 1, S4) **The committed log's cluster requests are ones `Recover` accepts**
(`clusterVerLogOk`, of the KV invariant's workload fact `logShape`, transferred to the committed
prefix `B` as `kv_log_plain`). -/
theorem kv_log_verOk (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ B ={⊤}=∗ ⌜clusterVerLogOk B⌝ := by
  iintro #Hinv #Hr #HB
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L B $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave %HBi := srvRLogLb_idx γ B $$ HB
  ihave %Hsh : iprop(⌜logShape γk.lm L⌝) $$ []
  · ihave #Hw' := Hw
    iunfold kvWork at Hw'; icases Hw' with ⟨%h, -⟩; ipureintro; exact h.1
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  refine srv_entry_transfer γ.ai0 B L clusterVerEntryOk ?_ ?_ ?_ HBi Hp.2.2
    (fun m hm => clusterVerEntryOk_of_entryShape γk.lm m (Hsh m hm))
  · intro m m' he h ht hd rq hdec
    have h1 := congrArg LogEntry.type he
    have h2 := congrArg LogEntry.data he
    simp only [EntryModel.toLE] at h1 h2
    exact h (h1 ▸ ht) (h2 ▸ hd) rq (h2 ▸ hdec)
  · intro m _ hd _ h; exact absurd hd h
  · intro m ht _ h0; rw [ht] at h0; exact absurd h0 (by decide)

/-- **Every conf change of a committed prefix is one the server's `applyConfChange` takes**
(`ccLogOk`, the KV invariant's workload fact `kvWork`; as `kv_log_plain` for `plainLog`). -/
theorem kv_log_ccOk (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ B ={⊤}=∗
      ⌜ccLogOk γ.raft B⌝ := by
  iintro #Hinv #Hr #HB
  -- (2026-10-30, the repair) no empty `ConfChangeV2` committed (`srv_committed_noV2`)
  ihave #HBc : isCommittedLogLb γ.raft.cl (srvLE γ B) $$ []
  · iunfold srvRLogLb at HB; icases HB with ⟨#H, -⟩; iexact H
  imod (srv_committed_noV2 γ (srvLE γ B) ⊤ CoPset.subseteq_top CoPset.subseteq_top)
    $$ [] with %Hv2
  · iframe Hr HBc
  have hnv : ∀ m ∈ B, ¬ (m.typ = W32 2 ∧ m.data = []) := by
    rintro m hm ⟨ht, hd⟩
    apply Hv2 m.toLE (by unfold srvLE; exact List.mem_map_of_mem (List.mem_append_right _ hm))
    exact ⟨hd, ht⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L B $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave %HBi := srvRLogLb_idx γ B $$ HB
  ihave %Hcc : iprop(⌜ccLogOk γ.raft L⌝) $$ []
  · iunfold kvWork at Hw; icases Hw with ⟨%h, -⟩; ipureintro; exact h.2.1
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  -- (2026-10-27) `B`'s entries are the server's log's or fillers
  have := srv_entry_transfer γ.ai0 B L
    (fun m => ¬ (m.typ = W32 2 ∧ m.data = []) → m.typ ≠ W32 0 → ccPolOk γ.raft m.data)
    (fun m m' he h hn => by
      have h1 := congrArg LogEntry.type he
      have h2 := congrArg LogEntry.data he
      simp only [EntryModel.toLE] at h1 h2
      rw [h1, h2]; rw [h1, h2] at hn; exact h hn)
    (fun m ht _ _ h => absurd ht h) (fun m ht hd hn => absurd ⟨ht, hd⟩ hn) HBi Hp.2.2
    (fun m hm _ => Hcc m hm)
  exact fun m hm => this m hm (hnv m hm)

/-- **The image facts, from the image's certificate** (see the file header): for the receiver at
the fresh cluster's start (`γr.raft = ⟨γ, [], 0⟩`, the start values of `NewServer.spec`), its
applied raft log `A` at the applied index `ai` below the snapshot's `i`, at least the boot log's
length, and its rest resource on the real backend `d` of the cluster `cl` (`hRO`): a committed
`A'` with `SnapImageFacts` at `memI` the model's members, mvcc's image of the model's history and
compaction revision at `A'` (`dbImage`'s, what the receiver opens the snapshot's backend with,
`dbImageA_open.law`) and that revision's permit (`E.Cp`, `restoreArgs.law`'s `crevOk`: the
committed compaction entries' claims, `crevOf_permit`, `crevOf_offM`), `kvApplied` and `srvRest`
given back. (Strict M1, 2026-11-06: over the restated `dbImage`; until then the restored log's
receipt `restoreRcptM` and the permits `crevPermAt`, mvcc's internals, from `imageAt`.) -/
theorem snapRecv_image (γ : SrvRaft) (γr : ReadNames) (E : apply.AEnv GF) (i ai : w64)
    (D : backend.Data) (d : mvcc.KBReal) (A : List EntryModel) (x : apply.ApplyKV) (cl : Loc)
    (H : IProp GF)
    (hraft : γr.raft = ⟨γ, [], W64 0⟩) (hc0 : γr.kv.c0 = W64 0)
    (hch : γr.kv.ch0 = apply.alarmChain false false false) (hlog0 : γr.kv.log0 = [[], []])
    (hai : uint.Z ai = uint.Z γr.raft.ai0 + A.length) (hi : uint.Z ai < uint.Z i)
    (hboot : (γ.boot.length : Int) ≤ uint.Z i)
    (hRO : E.RO = srvRestOwnH E.authMode d.γB cl H) :
    ⊢ srvKVInvs E γr -∗ srvImage γ i D -∗ kvApplied γr.raft γr.kv A x -∗ srvRest E γr A -∗
      membership.isRaftCluster cl ={⊤}=∗
      kvApplied γr.raft γr.kv A x ∗ srvRest E γr A ∗
      ∃ (A' : List EntryModel) (u : Bool), srvRLogLb γr.raft A' ∗
        ⌜SnapImageFacts γr d D cl i A A'
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem⌝ ∗
        mvcc.api.mvccImage D (kvModel γr.kv A') (crevOf γr.kv A') u ∗ E.Cp (crevOf γr.kv A') := by
  have hpre0 : γr.raft.pre = [] := by rw [hraft]
  have hai0 : γr.raft.ai0 = W64 0 := by rw [hraft]
  have hrr : γr.raft.raft = γ := by rw [hraft]
  iintro #Hinvs #Himg Hka Hrest #Hrc
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -, %Hcm, -⟩
  ihave #Hdb0 := (dbImage_of_srvImage (γ := γ) (γk := γr.kv) (i := i) (D := D) hc0 hch hlog0)
    $$ Himg
  ihave #Hdb : dbImage γr.raft γr.kv i D $$ []
  · rw [hraft]; iexact Hdb0
  iunfold dbImage at Hdb
  icases Hdb with ⟨%A', %u, #HA', %hA', #Him⟩
  obtain ⟨hlen', himA, hst⟩ := hA'
  unfold imageRestAt at himA
  obtain ⟨hci, htm, hrestL⟩ := himA
  -- (R4, 2026-11-07, `lean`'s) the leased image: its `lease` bucket the log's live leases' records,
  -- its other buckets the plain image's (`bkRestAtL_other`)
  have hrest := bkRestAtL_other hrestL
  iunfold kvApplied at Hka
  icases Hka with ⟨Hal, %Hch'⟩
  iunfold kvAppliedL at Hal
  icases Hal with ⟨#HA, Hhi, #Hc, %Hl⟩
  ihave %Hcmp := srvRLogLb_prefix γr.raft A A' $$ [HA HA']
  · iframe HA HA'
  have hz : uint.Z (W64 0) = 0 := rfl
  rw [hai0, hz] at hai hlen'
  have hAA' : A <+: A' := by
    rcases Hcmp with h | h
    · exact h
    · have := h.length_le; omega
  imod kv_log_ccOk γr.raft γr.kv A' $$ HkI HrI HA' with %Hcc
  -- (sweep repairs 1, S4) the committed log's cluster requests
  imod kv_log_verOk γr.raft γr.kv A' $$ HkI HrI HA' with %Hver
  imod kv_log_plain γr.raft γr.kv A' $$ HkI HrI HA' with %Hpl0
  have Hpl : plainLogM γr.kv.lm A' := Hpl0.1
  have hnl : ∀ (k : GoString) (id : w64), mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γr.kv A')) !! ⟨k⟩ = some id →
      id ∈ (appliedTable γr A').ids := by
    have hl0 : mvcc.LogNoLease γr.kv.log0 := by
      rw [hlog0]; intro cs hcs c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl <;> simp at hc
    intro k id h
    have hlv := keysLeasesLive_kvRaftOfOn γr.kv.c0 γr.kv.ch0 γr.kv.log0 (claimMask γr.kv.c0 A') hl0 k id h
    have ht : appliedTable γr A' = kvLeases γr.kv A' := by
      rw [kvLeases_offM _ A' Hpl]; unfold appliedTable; rw [hpre0, List.nil_append]
    rw [ht]; exact hlv
  -- the compaction revision's permit
  imod crevOf_permit γr.raft γr.kv A' $$ HkI HrI HA' with Hp
  -- the cluster's in-memory members, from the rest resource (S2–S4 Probe: in either lease mode,
  -- `srvRest_open`; the records leave the members, `restLeasesWith_mem`)
  ihave ⟨%f, %Hf, Hrest, HL, HG, #HRq, HU⟩ := srvRest_open E γr A $$ Hrest
  rw [hRO]
  iunfold srvRestOwnH at Hrest
  icases Hrest with ⟨Hro, HH⟩
  iunfold srvRestOwn at Hro
  icases Hro with ⟨Hrb, Hrn, Hmem, %Hmi⟩
  rw [apply.restLeasesWith_mem]
  ihave #HA'' : srvRLogLb γr.raft (γr.raft.pre ++ A') $$ []
  · rw [hpre0, List.nil_append]; iexact HA'
  have hLL : γr.raft.pre ++ A <+: γr.raft.pre ++ A' := (List.prefix_append_right_inj _).2 hAA'
  have hbl : γr.raft.raft.boot.length ≤ (γr.raft.pre ++ A').length := by
    rw [hpre0, hrr, List.nil_append]; omega
  have hcc' : ∀ m ∈ γr.raft.pre ++ A', m.typ ≠ W32 0 → ccWideOk γr.raft.raft.cfg m.data := by
    rw [hpre0, List.nil_append]
    intro m hm ht
    exact ccPolOk_wide _ _ (Hcc m hm ht)
  -- (route B) the entries within the boot log's length the boot policy's
  ihave %hbcc' := srv_bootPrefix_ccBoot γr.raft (γr.raft.pre ++ A') $$ [HrI HA'']
  · iframe HrI HA''
  ihave Hax := membership.clusterImageOk_restModel_holds cl γr.raft γr.kv.c0
    (γr.raft.pre ++ A) (γr.raft.pre ++ A') hpre0 hc0 hLL hbl hcc' hbcc'
    (by rw [hpre0, List.nil_append]; exact Hver) _ (fun _ => rfl) $$ Hrc HrI HA'' Hmem
  icases Hax with ⟨Hmem, %Himg⟩
  imodintro
  isplitl [Hhi]
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HA Hhi Hc
    ipureintro; exact ⟨Hl, Hch'⟩
  isplitl [Hrb Hrn Hmem HH HL HG HU]
  · iapply srvRest_close
    iexists f
    iframe HL HG HRq HU
    isplitr
    · ipureintro; exact Hf
    rw [hRO]
    iunfold srvRestOwnH
    iframe HH
    iunfold srvRestOwn
    iframe Hrb Hrn
    rw [apply.restLeasesWith_mem]
    iframe Hmem
    ipureintro; rw [← apply.restLeasesWith_mem f (srvIds E (appliedTable γr A).ids)]; exact Hmi
  iexists A', u
  iframe HA' Him
  isplitr
  · ipureintro
    have hb := image_bootBucketsNL d hrest
    exact {
      pre := hAA'
      len := by omega
      hst := hst
      nolease := hnl
      hmetaI := by obtain ⟨t, ht⟩ := htm; exact ⟨t, hci, ht⟩
      hlease := imageLeasesAt_of_bkRestAtL d hrestL
      halarm := hb.1
      hauthb := hb.2
      hmemb := image_membBucketsNL d hrest
      himg := clusterImageOk_of_NL d _ hrest Himg
      hA' := ⟨restModel_bk_of_NL d hrest, rfl⟩ }
  rw [Hcm.2.2]
  iunfold kvCpOk
  iexact Hp

/-- **The apply thread's KV ghost state jumps to the image's log** (`kv_cert_jump`): from its state
at the applied `A` and the image's committed `A'` extending it, its state at `A'` with the model
log certified, and the chain the start's. The length bound is the image's (`imageStOk`, the
sender's writer's). (Strict M1, 2026-11-06: no store certificate `certOk` of the restored log; the
restored store's raft witness is `E.Nx`'s, the KV model's of a committed log.) -/
theorem snapRecv_kv_jump (E : apply.AEnv GF) (γr : ReadNames) (A A' : List EntryModel)
    (x : apply.ApplyKV) (hA : A <+: A') (hlen : (kvModel γr.kv A').length < 2 ^ 63) :
    ⊢ srvKVInvs E γr -∗ kvApplied γr.raft γr.kv A x -∗ srvRLogLb γr.raft A' ={⊤}=∗
      ⌜x.chain = γr.kv.ch0⌝ ∗ kvAppliedL γr.raft γr.kv A' (kvModel γr.kv A') := by
  iintro #Hinvs Ha #Hlb
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨-, #HcI, -⟩
  iunfold kvApplied at Ha
  icases Ha with ⟨Ha, %Hch⟩
  imod kv_cert_jump γr.raft γr.kv ⊤ (fun _ _ => CoPset.mem_full) A A' x.log hA hlen
    $$ HcI Ha Hlb with Ha
  imodintro
  isplitr
  · ipureintro; exact Hch.1
  iexact Ha

/-- `kvApplied`'s pure facts: the KV at the model's log and compaction revision (`specSnapM`'s
`hxA`), kept. -/
theorem kvApplied_facts (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (x : apply.ApplyKV) :
    kvApplied (GF := GF) γ γk A x ⊢
      kvApplied γ γk A x ∗ ⌜x.log = kvModel γk A ∧ x.crev = crevOf γk A⌝ := by
  iintro H
  iunfold kvApplied at H
  icases H with ⟨Hl, %Hx⟩
  iunfold kvAppliedL at Hl
  icases Hl with ⟨#HA, Hhi, #Hc, %Hl⟩
  isplitl
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HA Hhi Hc
    ipureintro; exact ⟨Hl, Hx⟩
  · ipureintro; exact ⟨Hl, Hx.2⟩

/-- **`kvApplied` at the image's log for the restored state** `x'` (its log the model's, its chain
the start's: after `applySnapshot`, `NewUberApplier`'s chain with auth off and no alarm,
`alarmChain false false false`, which `γk.ch0` is). -/
theorem kvApplied_of_jump (γ : ServerRaftNames) (γk : KVNames) (A' : List EntryModel)
    (x' : apply.ApplyKV) (hlog : x'.log = kvModel γk A') (hch : x'.chain = γk.ch0)
    (hcr : x'.crev = crevOf γk A') :
    kvAppliedL (GF := GF) γ γk A' (kvModel γk A') ⊢ kvApplied γ γk A' x' := by
  iintro H
  iunfold kvApplied
  rw [hlog]
  iframe H
  ipureintro; exact ⟨hch, hcr⟩

/-- (2026-11-01, J8a-5) **`ep.confState` after a snapshot reports the voters**: the snapshot's
conf state (`srvSnapApplied`'s `csOptA`), certified (`rnApSnap`'s `snapshotCert`, valid by
`snapshotCert_valid`), is the membership after its committed prefix, the voters' simple one at every
index (`srv_confAt_simple`); not `nil`, since the voters hold the local member `lid`. -/
theorem epCsVoters_of_snap (γ : ServerRaftNames) (sv : SnapshotM) (cs : Loc) (lid : w64)
    (hpos : 0 < uint.Z sv.Metadata'.Index') (h61 : uint.Z sv.Metadata'.Index' < 2 ^ 61)
    (hlid : lid ∈ γ.raft.cfg) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗
      (letI := srvStor (GF := GF) γ.raft; snapshotCert γ.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists)) -∗
      csOptA cs DFrac.discard sv.Metadata'.ConfState' ={⊤}=∗ epCsVoters γ cs := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv #Hk #Hcs
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -⟩
  ihave #Hv := snapshotCert_valid γ.raft.cl srvClusterN sv hpos h61 $$ [Hc Hk]
  · iframe Hc Hk
  iunfold snapshotValid at Hv
  icases Hv with ⟨%l, %m, #Hlb, #Hm, -, %Hf⟩
  imod srv_confAt_simple γ l l.length (Nat.le_refl _) ⊤ (fun _ _ => CoPset.mem_full)
    (fun _ _ => CoPset.mem_full) $$ [Hinv Hlb] with #Hs
  · iframe Hinv Hlb
  ihave %Heq := confAt_agree γ.raft.cl l.length m (Membership.simple γ.raft.cfg) $$ [Hm Hs]
  · iframe Hm Hs
  subst Heq
  have hci : confStateIs sv.Metadata'.ConfState' (Membership.simple γ.raft.cfg) := Hf.2.2.2.1
  imodintro
  iunfold epCsVoters
  iunfold csOptA at Hcs
  icases Hcs with (%Hn | #H | #H)
  · exfalso
    have hv := hci.1
    rw [Hn.2] at hv
    exact List.not_mem_nil (hv.mem_iff.2 ((GMap.elem_of_elements _ lid).2 hlid))
  · iexists sv.Metadata'.ConfState'
    iframe H
    ipureintro; exact hci
  · iexists sv.Metadata'.ConfState'
    isplitl
    · iunfold csPts at H
      icases H with ⟨%a1, %a2, %a3, %a4, %pa, H⟩
      iNamed H
      iunfold csPts
      iexists a1, a2, a3, a4, pa
      simp only [named]
      iframe HV Hv HL Hl HO Ho HN Hn HA cA Hpb
      ipureintro; exact ⟨Hnn, fun h => by cases h⟩
    ipureintro; exact hci

/-- (S1b, 2026-11-17) **A certified snapshot's conf state lists at most the voters**: the voters'
simple one (`epCsVoters_of_snap`'s steps), of at most `2 ^ 20` voters (`srvMemOk`'s bound), within
the backend hooks' bound (`storage.csIdMax`). -/
theorem snap_csIdCount (γ : ServerRaftNames) (sv : SnapshotM)
    (hpos : 0 < uint.Z sv.Metadata'.Index') (h61 : uint.Z sv.Metadata'.Index' < 2 ^ 61)
    (hsz : GMap.size γ.raft.cfg ≤ 2 ^ 20) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗
      (letI := srvStor (GF := GF) γ.raft; snapshotCert γ.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists)) ={⊤}=∗
      ⌜storage.csIdCount sv.Metadata'.ConfState' ≤ storage.csIdMax⌝ := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv #Hk
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -⟩
  ihave #Hv := snapshotCert_valid γ.raft.cl srvClusterN sv hpos h61 $$ [Hc Hk]
  · iframe Hc Hk
  iunfold snapshotValid at Hv
  icases Hv with ⟨%l, %m, #Hlb, #Hm, -, %Hf⟩
  imod srv_confAt_simple γ l l.length (Nat.le_refl _) ⊤ (fun _ _ => CoPset.mem_full)
    (fun _ _ => CoPset.mem_full) $$ [Hinv Hlb] with #Hs
  · iframe Hinv Hlb
  ihave %Heq := confAt_agree γ.raft.cl l.length m (Membership.simple γ.raft.cfg) $$ [Hm Hs]
  · iframe Hm Hs
  subst Heq
  have hci : confStateIs sv.Metadata'.ConfState' (Membership.simple γ.raft.cfg) := Hf.2.2.2.1
  imodintro
  ipureintro
  exact csIdCount_simple_le _ _ hci hsz

/-- (2026-11-01, J8a-5) **The image's log ends at the snapshot's term**: the certified snapshot's
committed prefix (`snapshotValid`'s, of length its index, its last entry of its term) and the
image's committed log `A'` of the same length (from an empty prefix) agree. -/
theorem lastTermIs_of_snap (γ : ServerRaftNames) (sv : SnapshotM) (A' : List EntryModel)
    (hpos : 0 < uint.Z sv.Metadata'.Index') (h61 : uint.Z sv.Metadata'.Index' < 2 ^ 61)
    (hpre : γ.pre = []) (hlen : uint.Z sv.Metadata'.Index' = A'.length) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗
      (letI := srvStor (GF := GF) γ.raft; snapshotCert γ.raft.cl srvClusterN (snapTrip sv sv.Metadata'.ConfState'.lists)) -∗
      srvRLogLb γ A' -∗ ⌜lastTermIs A' sv.Metadata'.Term'⌝ := by
  letI := srvStor (GF := GF) γ.raft
  iintro #Hinv #Hk #HA
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -⟩
  ihave #Hv := snapshotCert_valid γ.raft.cl srvClusterN sv hpos h61 $$ [Hc Hk]
  · iframe Hc Hk
  iunfold snapshotValid at Hv
  icases Hv with ⟨%l, %m, #Hlb, -, -, %Hf⟩
  iunfold srvRLogLb at HA
  icases HA with ⟨#HA, -⟩
  icases isCommittedLogLb_agree γ.raft.cl l (srvLE γ A') $$ [Hlb HA] with %H
  · iframe Hlb HA
  ipureintro
  have hl : (srvLE γ A').length = l.length := by
    rw [srvLE_length, hpre, Hf.1]; simp only [List.length_nil, Nat.zero_add]
    have := uint_nat_eq sv.Metadata'.Index'; omega
  have heq : srvLE γ A' = l := by
    rcases H with h | h
    · exact (h.eq_of_length hl.symm).symm
    · exact h.eq_of_length hl
  have ht := Hf.2.2.1
  rw [← heq] at ht
  unfold srvLE at ht
  rw [hpre, List.nil_append, List.getLast?_map, Option.map_map] at ht
  unfold lastTermIs
  right
  exact ht

end lemmas

end EtcdGrove
end Perennial
