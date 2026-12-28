/-
**The boot backend's parameters** (`bootKB`, `bootP`, their facts `bootKB_P`) and the first start's file fact
(`fileHolds_of_fileFree`): the vocabulary of `bootstrapBackend`'s proof (`bootstrapBackend.lean`), moved out of
it (2026-12-02; names and statements unchanged).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootBackendLaws
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BuildLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-! ### The boot backend's parameters -/

section params
variable [GooseExts]

/-- **The server's bucket table** (`schema`'s buckets, by name and id): `Key`, `Meta`, `Lease`,
`Alarm`, `Auth`, `AuthUsers`, `AuthRoles`, `Members`, `MembersRemoved`, `Cluster`
(`server/storage/schema/bucket.go`). -/
def bootBT : GMap GoString w64 :=
  ((((((((((∅ : GMap GoString w64).insert mvcc.keyBI.name mvcc.keyBI.id).insert
    mvcc.metaBI.name mvcc.metaBI.id).insert mvcc.leaseBI.name mvcc.leaseBI.id).insert
    mvcc.alarmBI.name mvcc.alarmBI.id).insert mvcc.authBI.name mvcc.authBI.id).insert
    mvcc.authUsersBI.name mvcc.authUsersBI.id).insert mvcc.authRolesBI.name mvcc.authRolesBI.id).insert
    mvcc.membersBI.name mvcc.membersBI.id).insert mvcc.membersRemovedBI.name
    mvcc.membersRemovedBI.id).insert mvcc.clusterBI.name mvcc.clusterBI.id

/-- **The boot backend's instance** (`OpenBackend`'s names `γB`, its `*backend`, the store's
registration name `gx`), at the configuration's batch limit `lim`: the server's table, room for the
hook's four puts (the consistent index's three, keepfix (c), and the `confState`), not compacting. -/
abbrev bootKB (γB : backend.BNames) (be : Loc) (gx : GName) (lim : w64) : mvcc.KBReal :=
  ⟨γB, bootBT, 4, lim, be, gx, false⟩

/-- **The boot backend's parameters** (`bootKB`'s, whatever its names). -/
def bootP (lim : w64) : backend.BParams :=
  { BT := bootBT, HB := fun n => decide (n ≠ mvcc.keyName), SB := fun n => decide (n = mvcc.keyName),
    HK := fun n k => decide (n = go_etcd_io.etcd.server.v3.storage.schema.metaName ∧
      (k = go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes ∨
        k = go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes ∨
        k = go_etcd_io.etcd.server.v3.storage.schema.raftTermKeyBytes ∨
        k = go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)),
    RB := fun n => decide (n ∈ mvcc.restBuckets), hookMax := 4, limit := lim,
    FV := mvcc.metaRevVal, KV := mvcc.bucketKeyOk, HV := mvcc.kbHV,
    -- (claim tie step 4, G1(a) part 2) `KBReal.P`'s open-value key
    OK := true,
    -- (#102 item 11 stage 2, 2026-12-22) the stored storage version's value is checked (`kbHV`, `storageVersionOk`)
    VK := true }

theorem bootKB_P_eq (γB : backend.BNames) (be : Loc) (gx : GName) (lim : w64) :
    (bootKB γB be gx lim).P = bootP lim := rfl

/-- (#102 item 11 stage 2, 2026-12-22) The boot backend's parameters fit data holding meta keys and an accepted stored
storage version (`KBReal_WfAt`, for the parameters without a backend's names): what an open asks. -/
theorem bootP_WfAt {lim : w64} {D : backend.Data} {m : MetaCI} (hWf : (bootP lim).Wf) (h : metaIs D m)
    (hsv : mvcc.svKeyOk D) : (bootP lim).WfAt D := by
  refine ⟨hWf, fun _ => ?_⟩
  unfold backend.hvWfD backend.entWfD backend.hvEnt
  intro n k v hv hk
  by_cases hn : n = go_etcd_io.etcd.server.v3.storage.schema.metaName
  · subst hn
    exact kbHV_of_metaIs h hsv hv
  · exfalso
    have hn' : n ≠ go!"meta" := hn
    unfold backend.BParams.hvk bootP backend.svKey at hk
    simp [hn, hn'] at hk

/-- (#102 item 11 stage 2, 2026-12-22) Well-formed values at the boot backend's parameters bound the stored storage
version (`svKeyOk_of_hvWfD`, without a backend's names). -/
theorem svKeyOk_of_bootP {lim : w64} {D : backend.Data} (h : backend.hvWfD (bootP lim) D) : mvcc.svKeyOk D := by
  intro v hv
  have hk : (bootP lim).hvk go_etcd_io.etcd.server.v3.storage.schema.metaName go!"storageVersion" = true := by
    simp only [backend.BParams.hvk, bootP, backend.svKey]; decide
  exact ((h _ _ _ hv hk : mvcc.kbHV _ v)).2 rfl

theorem bootBT_lookup (n : GoString) (i : w64) (h : bootBT.lookup n = some i) :
    (n = mvcc.keyBI.name ∧ i = mvcc.keyBI.id) ∨ (n = mvcc.metaBI.name ∧ i = mvcc.metaBI.id) ∨
    (n = mvcc.leaseBI.name ∧ i = mvcc.leaseBI.id) ∨ (n = mvcc.alarmBI.name ∧ i = mvcc.alarmBI.id) ∨
    (n = mvcc.authBI.name ∧ i = mvcc.authBI.id) ∨
    (n = mvcc.authUsersBI.name ∧ i = mvcc.authUsersBI.id) ∨
    (n = mvcc.authRolesBI.name ∧ i = mvcc.authRolesBI.id) ∨
    (n = mvcc.membersBI.name ∧ i = mvcc.membersBI.id) ∨
    (n = mvcc.membersRemovedBI.name ∧ i = mvcc.membersRemovedBI.id) ∨
    (n = mvcc.clusterBI.name ∧ i = mvcc.clusterBI.id) := by
  simp only [bootBT, GMap.lookup_insert_eq_iff, GMap.lookup_empty] at h
  repeat' split at h
  all_goals (cases h <;> (subst_vars; try simp))

/-- The boot backend's parameters' facts of concrete buckets (no free variable left). -/
local macro "kbdec" : tactic =>
  `(tactic| (simp only [bootKB, mvcc.KBReal.P, backend.BParams.has, backend.BParams.hk]; decide))

variable {GF : BundledGFunctors} in
/-- **The boot backend's parameters** (`bootOk`'s `%Hbe`, `OpenBackend`'s `openPre`): sane at a
limit in range, mvcc's layout, the consistent index's keys, the hooks', the lessor's, and the
server's other buckets in the table. -/
theorem bootKB_P (γB : backend.BNames) (be : Loc) (gx : GName) (lim : w64)
    (h0 : 0 < sint.Z lim) (h1 : sint.Z lim ≤ 2 ^ 57) :
    mvcc.bridgeParams (bootKB γB be gx lim).P ∧ ciKeys (bootKB γB be gx lim).P ∧
      storage.hooksParams (bootKB γB be gx lim).P ∧ (bootKB γB be gx lim).P.Wf ∧
      (bootKB γB be gx lim).P.limit = lim ∧ mvcc.leaseParams (bootKB γB be gx lim).P ∧
      (bootKB γB be gx lim).P.has mvcc.alarmBI ∧ (bootKB γB be gx lim).P.has mvcc.authBI ∧
      (bootKB γB be gx lim).P.has mvcc.authUsersBI ∧ (bootKB γB be gx lim).P.has mvcc.authRolesBI ∧
      (bootKB γB be gx lim).P.has mvcc.membersBI ∧
      (bootKB γB be gx lim).P.has mvcc.membersRemovedBI ∧
      (bootKB γB be gx lim).P.has mvcc.clusterBI := by
  refine ⟨⟨by kbdec, by kbdec, fun _ => rfl, fun _ => rfl, by kbdec, by kbdec, fun _ => Iff.rfl⟩,
    ⟨by kbdec, by kbdec, by kbdec, by kbdec, by kbdec, by kbdec, by kbdec, fun _ _ h => h⟩,
    ⟨by kbdec, by kbdec, by kbdec, by kbdec, by kbdec⟩, ⟨?_, h0, h1, by kbdec, ?_⟩, rfl,
    ⟨by kbdec, by kbdec, fun k => ?_⟩, by kbdec, by kbdec, by kbdec, by kbdec, by kbdec,
    by kbdec, by kbdec⟩
  · intro n1 n2 i e1 e2
    have l1 := bootBT_lookup n1 i e1
    have l2 := bootBT_lookup n2 i e2
    rcases l1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases l2 with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | (exfalso; revert h; decide)
  · intro n h
    simp only [mvcc.KBReal.P, decide_eq_true_eq] at h ⊢
    simp [h]
  · have hne : ¬ (mvcc.leaseName = go_etcd_io.etcd.server.v3.storage.schema.metaName) := by
      decide
    simp only [mvcc.KBReal.P, backend.BParams.hk, hne, false_and, decide_false,
      Bool.and_false]

end params

section files
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A free name holds the empty database** (bbolt's `nameHolds`' second case: `Open` creates the
file, `O_CREATE`). -/
theorem fileHolds_of_fileFree (p : GoString) :
    backend.fileFree (GF := GF) p ⊢ backend.fileHolds p ∅ := by
  rcases hfs : backend.theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [backend.fileFree, backend.onFs_none hfs]
    iintro H; iexfalso; iexact H
  · simp only [backend.fileFree, backend.fileHolds, backend.onFs_some hfs]
    unfold backend.fileFreeF backend.fileHoldsF
    iintro ⟨%R, %d, %b, %dq, %j, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hcp, Hnm⟩
    obtain ⟨hp, hb, hi, hf⟩ := hp
    iexists R, d, b, dq, j, qc, h
    iframe Hinv Hsh Hp Hcp Hnm
    isplitr
    · ipureintro; exact ⟨hp, hb, hf⟩
    unfold bbolt.nameHolds
    iright
    ipureintro; exact ⟨hi, rfl⟩

end files

section sync
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (#92 item 8, 2026-12-10) **The caller's sync law of a crash-mode open's output** (`bootstrapBackend.spec`'s first
start): the open's frame `Qo` gives a lower bound `n` of the log, and, once `n` is committed, the synced frame `Qs`.
`bootstrapBackend` calls `syncBackendDir` when the open created the file (`!beExist`, the fork's ffcd2bf,
`bootstrap.go:332-340`), whose `osCommitLb n` the law turns into `Qs`; a caller holding the claim on the file's name
takes `n` at the claim's `next` and gets the name durable (`backend.nameAtFQJ_syncLaw`). `emp` in plain mode (the
plain open's `bPath` holds the claim; nothing is exported), and without the file extension (no crash-mode open). -/
def bootSyncLaw (mf : backend.BModeF HasLC.hasLC GF) (Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) :
    IProp GF :=
  match mf, backend.theFs GF with
  | .crash .., some c =>
    letI := c.S; letI := c.ok; letI := c.has
    iprop(∀ x, Qo x ={⊤}=∗ ∃ n : Nat, Fs.osLogLb n ∗ (Fs.osCommitLb n -∗ Qs x))
  | _, _ => iprop(emp)

/-- (#92 item 8) **The frame `bootstrapBackend`'s first start leaves on the open's output**: the open's `Qo` when the
file existed (no sync), the synced `Qs` when the open created it. -/
def bootQoS (beExist : Bool) (Qo Qs : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => if beExist then Qo x else Qs x

/-- (#92 item 8) Without a synced frame of its own, the open's frame stays. -/
theorem bootQoS_self (beExist : Bool) (Q : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) :
    bootQoS beExist Q Q = Q := by
  funext x; unfold bootQoS; split <;> rfl

/-- (#92 item 8) **The trivial sync law** (`Qs := Qo`, the bound at `0`): for a caller that exports nothing. -/
theorem bootSyncLaw_self (mf : backend.BModeF HasLC.hasLC GF) (Q : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) :
    ⊢ bootSyncLaw mf Q Q := by
  unfold bootSyncLaw
  split
  · rename_i c _
    letI := c.S; letI := c.ok; letI := c.has
    iintro %x HQ
    imod Fs.osLogLb_0 (L := hG.goose_localGS) with #Hlb
    imodintro
    iexists 0
    iframe Hlb
    iintro -
    iexact HQ
  · iempintro

end sync

end EtcdGrove
end Perennial
