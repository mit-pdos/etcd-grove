/-
**The mode-`on` image certificate** (the auth-on snapshot plan's Q3 (b) and F8,
`notes/snapshot-auth-on-plan.md`): the auth buckets of a backend's data (`authDataOf`,
`authBucketsAt`), the image of a cluster with auth on (`imageAtOn`, `dbImageOn`, `srvImageOn`, beside
`InvImage.lean`'s mode-off ones), and the certificate in the cluster's mode (`srvImageM`), which the
network carries (`srvNet`, `InvApplyAll.lean`). Moved out of the Draft, `AuthSrv.lean` and
`ServerOn.lean` (`srvAuthSt0`), below `InvApplyAll`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvAuthBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3

-- `srvAuthSt0` is `KVModelM.lean`'s (the KV model in either mode, below the server's store invariant).

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The rest buckets after `NewAuthStore` on the buckets `r` (its buckets created, the revision
`1` committed: `NewAuthStore`'s axiom's post). -/
abbrev authBucketsAfter (r : GMap GoString backend.BktData) : GMap GoString backend.BktData :=
  ((r.insert go!"auth" authBoot).insert go!"authUsers" ∅).insert go!"authRoles" ∅

/-- **The auth buckets of the buckets `r`** (a backend's data, or the tracked view of it,
`backend.rbData P D`): what the decoding `schema.authBucketsAre` reads. -/
def authDataOf (r : GMap GoString backend.BktData) : schema.AuthData :=
  ⟨(r.lookup go!"auth").getD ∅, (r.lookup go!"authUsers").getD ∅,
    (r.lookup go!"authRoles").getD ∅⟩

/-- **The auth buckets of `r` hold the state `st`** (`schema.authBucketsAre` of `authDataOf r`),
its revision a `uint64` (the bucket stores `u64Be (W64 st.revision)`, which alone does not bound
`st.revision`: the read contract's `uint.nat x = st.revision` needs it; review round 1's F2).
(Q3 (b)'s boot form, "empty buckets at the boot state", is not needed: what `NewAuthStore` leaves
holds `bump bootState`, `authBucketsAt_after`, so every image decodes with this one form.) -/
def authBucketsAt (st : auth.AuthState) (r : GMap GoString backend.BktData) : Prop :=
  schema.authBucketsAre st (authDataOf r) ∧ st.revision < 2 ^ 64

/-- **What `NewAuthStore` leaves holds the start's state** `bump bootState` (its buckets created,
the revision `1` committed): so an image taken before any admin entry decodes to `srvAuthSt0`. -/
theorem authBucketsAt_after (r : GMap GoString backend.BktData) :
    authBucketsAt (auth.bump auth.bootState) (authBucketsAfter r) := by
  have hA : ((authBucketsAfter r).lookup go!"auth").getD ∅ = authBoot := by
    simp [authBucketsAfter, GMap.lookup_insert_eq_iff]
  have hU : ((authBucketsAfter r).lookup go!"authUsers").getD ∅ = ∅ := by
    simp [authBucketsAfter, GMap.lookup_insert_eq_iff]
  have hR : ((authBucketsAfter r).lookup go!"authRoles").getD ∅ = ∅ := by
    simp [authBucketsAfter, GMap.lookup_insert_eq_iff]
  unfold authBucketsAt
  refine ⟨?_, by simp [auth.bump, auth.bootState]⟩
  unfold authDataOf schema.authBucketsAre
  rw [hA, hU, hR]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n v h; simp at h
  · intro n v h; simp at h
  · intro v h
    simp [authBoot, schema.authRevisionKey, GMap.lookup_insert_eq_iff] at h
    subst h; exact u64Be_length _
  · simp [schema.enabledOf, authBoot, schema.authEnabledKey, schema.authRevisionKey,
      GMap.lookup_insert_eq_iff, auth.bump, auth.bootState]
  · simp [authBoot, schema.authRevisionKey, GMap.lookup_insert_eq_iff, auth.bump, auth.bootState]
  · intro n; simp [auth.bump, auth.bootState]
  · intro n v h; simp at h
  · intro n; simp [auth.bump, auth.bootState]
  · intro n v h; simp at h

/-- **`D` holds the rest model's buckets but the auth ones, with the records of the leases `T`**
(auth-lease S3a, Draft rev 5 §5: the auth-on image carries the leases, as the off leased image
`bkRestAtL` does): at some TTLs `f` at least the table's requests. -/
def bkRestAtNAL (T : LeaseTable) (c0 : w64) (bootLog : List EntryM) (L : List EntryModel)
    (D : backend.Data) : Prop :=
  ∃ f : w64 → w64, leaseTTLsGeReq T f ∧ ∀ n ∈ restBuckets, ¬ auth.authBkts n →
    D.lookup n = (apply.restLeasesWith f T.ids (restModel c0 bootLog L)).bk.lookup n

/-- **The mode-`on` image certificate's server parts** (pure; R4, 2026-11-07, `imageRestAt`'s
mode-on twin: `lean`'s `imageAtOn` without its `Key`-bucket/compaction-records and `IdxWf`
conjuncts, which mvcc's `mvccImage` holds): the meta keys, the rest buckets but the auth ones the
rest model's at the raft log `L` with (auth-lease S3a, Draft rev 5 §5) the records of the mode-on
model's leases at `L` (`bkRestAtNAL`; until then an auth-on log granted no lease and the lease bucket
was the model's, empty), and the auth buckets the auth state after the server's entries `A`
(`kvAuth`). -/
def imageRestAtOn (γk : KVNames) (bootLog : List EntryM) (i : w64)
    (L A : List EntryModel) (D : backend.Data) : Prop :=
  backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
    (∃ t : w64, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) ∧
    bkRestAtNAL (kvLeases γk L) γk.c0 bootLog L D ∧
    authBucketsAt (kvAuth γk A) D

/-- **`dbImage` in the mode `on`** (persistent): of a committed prefix `A` of the server's log
ending at `i`, mvcc's `mvccImage` of the mode-on KV model's history (`kvModel`) at the log's
compaction revision (`crevOf`, the apply thread's: `kvAppliedOn`, N3 m3a-ii; until then `-1`), an
unfinished compaction recorded iff `u`, the state reachable and short (`imageStOk`), and the
server's parts `imageRestAtOn`. (R4, 2026-11-07, as `dbImage`'s strict M1 restatement; until then
`imageAtOn`, over mvcc's internal key image `keyImageM`, `IdxWf`, with the receipt beside it.) -/
def dbImageOn (γ : ServerRaftNames) (γk : KVNames) (i : w64)
    (D : backend.Data) : IProp GF :=
  iprop(∃ (A : List EntryModel) (u : Bool), srvRLogLb γ A ∗
    ⌜uint.Z i = uint.Z γ.ai0 + A.length ∧ imageRestAtOn γk γ.raft.boot i (γ.pre ++ A) A D ∧
      imageStOk (kvModel γk A) (crevOf γk A) ∧
      -- (claim tie step 4, A3, ledger 2026-12-08) the claim key's number the log's claim
      claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γk (γ.pre ++ A)⌝ ∗
    mvcc.api.mvccImage D (kvModel γk A) (crevOf γk A) u)

instance dbImageOn_persistent (γ : ServerRaftNames) (γk : KVNames)
    (i : w64) (D : backend.Data) : Persistent (dbImageOn (GF := GF) γ γk i D) := by
  unfold dbImageOn; infer_instance

/-- **The image certificate of a cluster with auth on** (Q3 (b); the network's when the cluster
runs auth on, `srvImageM`): `srvImage`'s, the
start's chain the mode `on`'s and the model's start state `srvAuthSt0`. -/
def srvImageOn (γ : SrvRaft) (i : w64) (D : backend.Data) : IProp GF :=
  iprop((∃ γk : KVNames, ⌜γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧
    γk.log0 = [[], []]⌝ ∗ dbImageOn ⟨γ, [], W64 0⟩ γk i D) ∗
    (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)))

/-- **The image certificate in the cluster's auth mode** (decision 7; #7-on (b), the user's go-ahead
of 2026-11-03 after review R1's F8): `srvImageOn` when the cluster runs auth on, `srvImage`
otherwise (by `rfl`). Keyed on the **cluster's** mode, not a member's `E.authMode`: the certificate
travels in the cluster's network payload (`srvNet`), which every member's transport and snapshot
directory share. The mode is a field of `SrvRaft` (`authOn`, set by the allocator
`srvLogInv_alloc`, whose callers `NewServerAlloc`/`NewServerAllocOn` know it), and the member's KV
invariant ties it to the member's (`kvInv`: off, `kvInvOn`: on): every member of a cluster runs in
its mode. -/
def srvImageM (on : Bool) (γ : SrvRaft) (i : w64) (D : backend.Data) : IProp GF :=
  match on with
  | true => srvImageOn γ i D
  | false => srvImage γ i D

instance srvImageOn_persistent (γ : SrvRaft) (i : w64) (D : backend.Data) :
    Persistent (srvImageOn (GF := GF) γ i D) := by
  unfold srvImageOn; infer_instance

theorem srvImageM_off (γ : SrvRaft) : srvImageM (GF := GF) false γ = srvImage γ := rfl

instance srvImageM_persistent (on : Bool) (γ : SrvRaft) (i : w64) (D : backend.Data) :
    Persistent (srvImageM (GF := GF) on γ i D) := by
  cases on
  · simp only [srvImageM]; infer_instance
  · simp only [srvImageM]; infer_instance

theorem srvImageM_on (γ : SrvRaft) : srvImageM (GF := GF) true γ = srvImageOn γ := rfl

end defs

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The image certificate is the same at every generation** (D6-T7, 2026-11-25): its parts are
global ghost state (the log's lower bound) and pure facts, and mvcc's `mvccImage`, by
`mvcc.api.mvccImage_gen`. What the member's crash law (`memberGen_crash_law_holds`) gives T6's
`snapDir_crash.law` as its `img → img'`. Both generations at the Go context `lctx` of the program's
instances. -/
theorem srvImageM_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF) (on : Bool)
    (γ : SrvRaft) (i : w64) (D : backend.Data) :
    srvImageM (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) on γ i D ⊢
      srvImageM (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) on γ i D := by
  cases on
  · unfold srvImageM srvImage dbImage
    -- (keepfix-d, 7i) the term row: raft's committed log, the same at every generation
    exact sep_mono (exists_mono fun γk => sep_mono .rfl <| exists_mono fun A => exists_mono fun u =>
      sep_mono .rfl <| sep_mono .rfl (mvcc.api.mvccImage_gen G L L' ..).1) .rfl
  · unfold srvImageM srvImageOn dbImageOn
    -- (keepfix-d, 7i) the term row: raft's committed log, the same at every generation
    exact sep_mono (exists_mono fun γk => sep_mono .rfl <| exists_mono fun A => exists_mono fun u =>
      sep_mono .rfl <| sep_mono .rfl (mvcc.api.mvccImage_gen G L L' ..).1) .rfl

end gen

end EtcdGrove
end Perennial
