/-
Package initialization instances for etcd's consistent index (`server/v3/etcdserver/cindex`)
and the packages it imports: `storage/schema` (partly translated: its `cindex.go`). The
backend's and `client/pkg/v3/verify`'s are in `storage/backend/Base.lean` (2026-10-12: moved
there when the backend got bodies). The standard-library ones (`sync`, `sync/atomic`,
`encoding/binary`) are Perennial's.

As in `Cache/Base.lean`, the package facts are assumptions about package initialization,
not proved from `initialize'` (schema's initializer runs the axiomatized initializers of
its untranslated variables). They are `True` except for the `schema` variables the consistent
index and the mvcc store read: the `Meta` and `Key` buckets (the values `bucket.go` makes,
`bucketIs`) and the two key names of `cindex.go`, each a fixed read-only value
(`globalAddr X ↦□ v`), the key names holding their bytes.
-/
module

public import Code.go_etcd_io.etcd.server.v3.etcdserver.cindex
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.cindex
public import Perennial.Proof.ProofPrelude
public import Perennial.Proof.sync
public import Perennial.Proof.sync.atomic
public import Perennial.Proof.encoding.binary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
-- schema imports auth, etcdserverpb and zap since N4c (2026-10-17: `NewAuthBackend`, `alarmBackend`)
public import Proof.go_etcd_io.etcd.server.v3.auth.Base
-- (prove-initleft, 2026-11-21) schema imports semver and version (`schemaChanges`)
public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit
-- schema imports the WAL (#102 item 11 stage 2, 2026-12-22: `UnsafeMigrate`'s `wal.Version`)
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit
-- (b1-schema, 2026-12-04) `schemaChanges`' map type in the fact (its keys' `DecidableEq`)
public import Proof.github_com.Masterminds.semver.v3.DecEq
public import Perennial.Proof.sync.RWMutexGuard
-- schema imports leasepb since 2026-11-19 (`UnsafeDeleteLease`)
public import Code.go_etcd_io.etcd.server.v3.lease.leasepb
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasepb

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

-- `server/v3/lease/leasepb` (types only: the lease's protobuf message; schema imports it since
-- 2026-11-19, `UnsafeDeleteLease`; until then in the lessor's `Base.lean`)
namespace go_etcd_io.etcd.server.v3.lease.leasepb

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasepb :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasepb :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.lease.leasepb

namespace go_etcd_io.etcd.server.v3.storage.schema

/-- The bytes of the key under which the consistent index is stored. -/
def ciKeyBytes : GoString := go!"consistent_index"

/-- The bytes of the key under which its term is stored. -/
def termKeyBytes : GoString := go!"term"

/-- `schema.MetaConsistentIndexRaftTermName` (fork b1512efdd, `schema/bucket.go:94-96`). -/
def raftTermKeyBytes : GoString := go!"consistentIndexRaftTerm"

/-- `schema.MetaLeasePrimaryClaimName` (the lease-timing fix, `schema/bucket.go`; lease timing S5 stage B,
2026-12-07): the meta key of the latest applied lease-primary claim. -/
def leasePrimaryClaimKeyBytes : GoString := go!"leasePrimaryClaim"

/-- The name of the `Key` bucket (`keyBucketName`). -/
def keyName : GoString := go!"key"

/-- The name of the `Meta` bucket (`metaBucketName`). -/
def metaName : GoString := go!"meta"

/-- The names of the auth buckets (`authBucketName`, `authUsersBucketName`, `authRolesBucketName`;
the auth plan's S1, 2026-10-23). -/
def authName : GoString := go!"auth"
def authUsersName : GoString := go!"authUsers"
def authRolesName : GoString := go!"authRoles"

/-- The name of the lessor's `Lease` bucket (`leaseBucketName`; leases T3, 2026-10-25). -/
def leaseName : GoString := go!"lease"

/-- `b` is the `Bucket` value `bucket{id, name, safeRangeBucket: safe}` (`bucket.go`'s
`backend.Bucket(bucket{...})`), its name's slice holding `name`, read-only. -/
def bucketIs (b : GoInterface) (id : w64) (name : GoString) (safe : Bool) : IProp GF :=
  iprop(∃ s : GoSlice,
    ⌜b = interface.mkOk bucket.ty #({ id' := id, name' := s, safeRangeBucket' := safe } : bucket)⌝ ∗
    s ↦*□ name)

instance bucketIs_persistent (b : GoInterface) (id : w64) (name : GoString) (safe : Bool) :
    Persistent (bucketIs (GF := GF) b id name safe) := by
  unfold bucketIs; infer_instance

/-- (b1-schema, 2026-12-04) The bytes of `MetaStorageVersionName` (`bucket.go`), the `Meta` key of the
storage version (`version.go`'s `UnsafeReadStorageVersion`). -/
def svKeyBytes : GoString := go!"storageVersion"

/-- (#102 item 11 stage 2, 2026-12-22) `a` is one of the two `action`s `schemaChanges`' entries hold (`actions.go`,
`changes.go`'s `addNewField(Meta, MetaStorageVersionName, emptyStorageVersion)`): it sets the storage version's key of
`Meta` to the empty string, or it deletes that key. -/
def svAct (a : GoInterface) : IProp GF :=
  iprop(∃ (b : GoInterface) (k : GoSlice), globalAddr Meta ↦□ b ∗ k ↦*□ svKeyBytes ∗
    ((∃ e : GoSlice, e ↦*□ ([] : List w8) ∗ ⌜a = interface.mkOk setKeyAction.ty #(setKeyAction.mk b k e)⌝) ∨
      ⌜a = interface.mkOk deleteKeyAction.ty #(deleteKeyAction.mk b k)⌝))

instance svAct_persistent (a : GoInterface) : Persistent (svAct (GF := GF) a) := by
  unfold svAct; infer_instance

/-- (b1-schema, 2026-12-04) `s` is one of `schemaChanges`' values (a `[]schemaChange`, `schema.go`), read-only,
each element a `simpleSchemaChange` (what `addNewField` makes, `changes.go`): the `upgradeAction`/
`downgradeAction` `newMigrationStep` calls on it dispatch to that type's methods; (#102 item 11 stage 2, 2026-12-22)
both its actions are `svAct`s. -/
def scSlice (s : GoSlice) : IProp GF :=
  iprop(∃ cs : List GoInterface, s ↦*□ cs ∗
    □ ∀ c : GoInterface, ⌜c ∈ cs⌝ -∗ ∃ x : simpleSchemaChange, ⌜c = interface.mkOk simpleSchemaChange.ty #x⌝ ∗
      svAct x.upgrade' ∗ svAct x.downgrade')

instance scSlice_persistent (s : GoSlice) : Persistent (scSlice (GF := GF) s) := by
  unfold scSlice; infer_instance

/-- A slice of the one change `addNewField(Meta, MetaStorageVersionName, emptyStorageVersion)` is a `scSlice`. -/
theorem scSlice_single (s : GoSlice) (b : GoInterface) (k e : GoSlice) :
    (s ↦*□ [interface.mkOk simpleSchemaChange.ty
        #(simpleSchemaChange.mk (interface.mkOk setKeyAction.ty #(setKeyAction.mk b k e))
          (interface.mkOk deleteKeyAction.ty #(deleteKeyAction.mk b k)))] : IProp GF) ∗
      globalAddr Meta ↦□ b ∗ k ↦*□ svKeyBytes ∗ e ↦*□ ([] : List w8) ⊢ scSlice s := by
  iintro ⟨#Hs, #Hb, #Hk, #He⟩
  unfold scSlice
  iexists _
  iframe Hs
  iintro !> %c %hc
  simp only [List.mem_singleton] at hc
  iexists _
  isplitr
  · ipureintro; exact hc
  unfold svAct
  isplitl []
  · iexists b, k
    iframe Hb Hk
    ileft; iexists e; iframe He; ipureintro; rfl
  · iexists b, k
    iframe Hb Hk
    iright; ipureintro; rfl

/-- An empty slice literal is a `scSlice`. -/
theorem scSlice_empty (s : GoSlice) :
    (s ↦*□ List.replicate (go.arrayLiteralSize ([] : List keyed_element)).toNat (zero_val GoInterface) :
      IProp GF) ⊢ scSlice s := by
  iintro #Hs
  unfold scSlice
  iexists _
  iframe Hs
  iintro !> %c %hc
  exfalso
  simp [go.arrayLiteralSize] at hc

/-- The versions `schemaChanges` has an entry for: `3.6`, `3.7` and `3.8` (`schema.go`). -/
def scKey (k : github_com.Masterminds.semver.v3.Version) : Prop :=
  k.major' = W64 3 ∧ 6 ≤ uint.Z k.minor' ∧ uint.Z k.minor' ≤ 8

/-- (b1-schema, 2026-12-04) Every value of the map `m` (`schemaChanges`') is a `scSlice`; (#102 item 11 stage 2,
2026-12-22) its keys are `scKey`s. -/
def schemaChangesOk (m : GMap github_com.Masterminds.semver.v3.Version GoSlice) : IProp GF :=
  iprop(□ ∀ (k : github_com.Masterminds.semver.v3.Version) (s : GoSlice), ⌜m !! k = some s⌝ -∗ scSlice s ∗ ⌜scKey k⌝)

instance schemaChangesOk_persistent (m : GMap github_com.Masterminds.semver.v3.Version GoSlice) :
    Persistent (schemaChangesOk (GF := GF) m) := by
  unfold schemaChangesOk; infer_instance

/-- The map literal of `schemaChanges` (three entries) is `schemaChangesOk`. -/
theorem schemaChangesOk_three (k1 k2 k3 : github_com.Masterminds.semver.v3.Version) (s1 s2 s3 : GoSlice)
    (h1 : scKey k1) (h2 : scKey k2) (h3 : scKey k3) :
    scSlice (GF := GF) s1 ∗ scSlice s2 ∗ scSlice s3 ⊢
      schemaChangesOk (<[k3 := s3]> (<[k2 := s2]>
        (<[k1 := s1]> (∅ : GMap github_com.Masterminds.semver.v3.Version GoSlice)))) := by
  iintro ⟨#H1, #H2, #H3⟩
  unfold schemaChangesOk
  iintro !> %k %s %h
  simp only [GMap.lookup_insert_eq_iff, GMap.lookup_empty] at h
  by_cases e3 : k3 = k
  · simp only [e3, ↓reduceIte, Option.some.injEq] at h
    subst h e3; iframe H3; ipureintro; exact h3
  · simp only [e3, ↓reduceIte] at h
    by_cases e2 : k2 = k
    · simp only [e2, ↓reduceIte, Option.some.injEq] at h
      subst h e2; iframe H2; ipureintro; exact h2
    · simp only [e2, ↓reduceIte] at h
      by_cases e1 : k1 = k
      · simp only [e1, ↓reduceIte, Option.some.injEq] at h
        subst h e1; iframe H1; ipureintro; exact h1
      · simp [e1] at h

/-- `schema`'s package facts: the `Meta` bucket and the two key names of `cindex.go`, and the
`Key` bucket (the mvcc store's), the two buckets as `bucket.go` makes them (`bucketIs`: id 2,
`"meta"`, not safe-range; id 1, `"key"`, safe-range; 2026-10-13: they were only some values,
before `bucket.go` was translated); (item 8, 2026-10-17: moved here from the server's and
mvcc's facts) `AllBuckets` some slice and the compaction's two key names (`bucket.go`); and (the
auth plan's S1, 2026-10-23) the three auth buckets (ids 20, 21, 22, not safe-range), the auth
bucket's two key names and `auth.go`'s `authEnabled`/`authDisabled` values (`[]byte{1}`,
`[]byte{0}`), after the earlier conjuncts (every destructuring's trailing `-` keeps them); and
(leases T3, 2026-10-25) the lessor's `Lease` bucket (id 3, not safe-range); (prove-ps2-members,
2026-11-22) the membership's `Members`, `MembersRemoved` and `Cluster` buckets (ids 10, 11, 5, not
safe-range), the last two last; (prove-ps2-v3alarm, 2026-11-24) the alarm store's `Alarm` bucket (id 4, not
safe-range); (keepfix (c), 2026-11-28) the raft-term key's name (`cindex.go`); (b1-schema, 2026-12-04, for
`schema.Validate`) the storage version's key name and `schemaChanges`, the map of `scSlice`s; (recover-b5 B10,
2026-12-04, for `membershipBackend.ClusterVersionFromBackend`/`DowngradeInfoFromBackend`) the `Cluster` bucket's
two key names (`bucket.go`: `ClusterClusterVersionKeyName`, `ClusterDowngradeKeyName`); (lease timing S5 stage B,
2026-12-07, for `schema.UnsafeUpdateLeasePrimaryClaim`/`UnsafeReadLeasePrimaryClaim`) the lease-primary claim's key name,
last. -/
abbrev schemaInit : IProp GF :=
  iprop((∃ b : GoInterface, globalAddr Meta ↦□ b ∗ bucketIs b (W64 2) metaName false) ∗
    (∃ s : GoSlice, globalAddr MetaConsistentIndexKeyName ↦□ s ∗ s ↦*□ ciKeyBytes) ∗
    (∃ s : GoSlice, globalAddr MetaTermKeyName ↦□ s ∗ s ↦*□ termKeyBytes) ∗
    (∃ b : GoInterface, globalAddr Key ↦□ b ∗ bucketIs b (W64 1) keyName true) ∗
    (∃ sl : GoSlice, globalAddr AllBuckets ↦□ sl) ∗
    (∃ s : GoSlice, globalAddr ScheduledCompactKeyName ↦□ s ∗ s ↦*□ (go!"scheduledCompactRev" : GoString)) ∗
    (∃ s : GoSlice, globalAddr FinishedCompactKeyName ↦□ s ∗ s ↦*□ (go!"finishedCompactRev" : GoString)) ∗
    (∃ b : GoInterface, globalAddr Auth ↦□ b ∗ bucketIs b (W64 20) authName false) ∗
    (∃ b : GoInterface, globalAddr AuthUsers ↦□ b ∗ bucketIs b (W64 21) authUsersName false) ∗
    (∃ b : GoInterface, globalAddr AuthRoles ↦□ b ∗ bucketIs b (W64 22) authRolesName false) ∗
    (∃ s : GoSlice, globalAddr AuthEnabledKeyName ↦□ s ∗ s ↦*□ (go!"authEnabled" : GoString)) ∗
    (∃ s : GoSlice, globalAddr AuthRevisionKeyName ↦□ s ∗ s ↦*□ (go!"authRevision" : GoString)) ∗
    (∃ s : GoSlice, globalAddr authEnabled ↦□ s ∗ s ↦*□ [W8 1]) ∗
    (∃ s : GoSlice, globalAddr authDisabled ↦□ s ∗ s ↦*□ [W8 0]) ∗
    (∃ b : GoInterface, globalAddr Lease ↦□ b ∗ bucketIs b (W64 3) leaseName false) ∗
    (∃ b : GoInterface, globalAddr Members ↦□ b ∗ bucketIs b (W64 10) go!"members" false) ∗
    (∃ s : GoSlice, globalAddr MetaConfStateName ↦□ s ∗ s ↦*□ (go!"confState" : GoString)) ∗
    (∃ b : GoInterface, globalAddr MembersRemoved ↦□ b ∗ bucketIs b (W64 11) go!"members_removed" false) ∗
    (∃ b : GoInterface, globalAddr Cluster ↦□ b ∗ bucketIs b (W64 5) go!"cluster" false) ∗
    (∃ b : GoInterface, globalAddr Alarm ↦□ b ∗ bucketIs b (W64 4) go!"alarm" false) ∗
    (∃ s : GoSlice, globalAddr MetaConsistentIndexRaftTermName ↦□ s ∗ s ↦*□ raftTermKeyBytes) ∗
    (∃ s : GoSlice, globalAddr MetaStorageVersionName ↦□ s ∗ s ↦*□ svKeyBytes) ∗
    (∃ (msc : Loc) (m : GMap github_com.Masterminds.semver.v3.Version GoSlice),
      globalAddr schemaChanges ↦□ msc ∗ msc ↦$□ m ∗ schemaChangesOk m) ∗
    (∃ s : GoSlice, globalAddr ClusterClusterVersionKeyName ↦□ s ∗ s ↦*□ (go!"clusterVersion" : GoString)) ∗
    (∃ s : GoSlice, globalAddr ClusterDowngradeKeyName ↦□ s ∗ s ↦*□ (go!"downgrade" : GoString)) ∗
    (∃ s : GoSlice, globalAddr MetaLeasePrimaryClaimName ↦□ s ∗ s ↦*□ leasePrimaryClaimKeyBytes))

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema :=
  define_is_pkg_init schemaInit
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.storage.schema

namespace go_etcd_io.etcd.server.v3.etcdserver.cindex

instance isPkgInit_inst :
    IsPkgInit (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex :=
  define_is_pkg_init iprop(True)
instance get_isPkgInit_wf_inst [EtcdGrove.prometheus.PromRegGS GF] :
    GetIsPkgInitWf (IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex :=
  build_get_is_pkg_init_wf

end go_etcd_io.etcd.server.v3.etcdserver.cindex

end init

namespace EtcdGrove

section slots
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

end slots

end EtcdGrove

end Perennial
