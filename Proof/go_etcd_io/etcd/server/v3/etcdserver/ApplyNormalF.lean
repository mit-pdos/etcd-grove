/- Lean-first (no Rocq counterpart). I-L.

**`applyEntryNormal.specOn` restricted to some entries** (zeldovich-4's applyNormal lead, 2026-12-13): `specOnF links prs P F`
is `specOn links prs`'s triple for the calls with `P γr` and `F v3 m.data` only (the same text, two more premises). It lets a proof
at a link that does not yet cover every arm (the installed writer, `writerLink`/`srvPr`) state the arms it covers, and
the pieces combine (`specOnF_or`) into `specOn` (`specOn_of_specOnF`). Defs tier: a definition and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BatchWrites
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyLeaseTicket

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section variants
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-L) **The Stage 1 deployment's names** (codex-1's ruling, #92 7685089364): a cluster that grants no lease
(`lm = .none`) and runs without auth (`au = false`). The installed writer's normal-entry proof is at these names; the
caller gets them from the deployment (`memberClOk`), along the generation's names. -/
def stageNames (γr : ReadNames) : Prop := γr.kv.lm = .none ∧ γr.kv.au = false

/-- (I-L) **A normal entry whose request leaves the rest image alone, by dispatch** (codex-1's `keepsRest`, stated on
the entry, in this package: `m1/WriterBatchClose.noRestChange` turns it into the image identity): not a cluster save,
grant, revocation, alarm request or admin step. -/
def keepsRestE (m : EntryModel) : Prop :=
  m.typ = W32 0 ∧ m.data ≠ [] ∧ ∃ rq, apply.irrDecode m.data = some rq ∧
    apply.dispatchKind rq ≠ .clusterVersionSet ∧ apply.dispatchKind rq ≠ .clusterMemberAttrSet ∧
    apply.dispatchKind rq ≠ .leaseGrant ∧ apply.dispatchKind rq ≠ .leaseRevoke ∧ apply.dispatchKind rq ≠ .alarm ∧
    (adminDispatchKind (apply.dispatchKind rq) ≠ true ∨ apply.authQueryOk rq)

theorem keepsRestE_kind {m : EntryModel} {rq : apply.IRRModel} (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .leasePrimary ∨ apply.dispatchKind rq = .compaction ∨
      apply.dispatchKind rq = .authenticate ∨ apply.isKVKind (apply.dispatchKind rq) = true) :
    keepsRestE m := by
  refine ⟨ht, hd, rq, hdec, ?_⟩
  generalize apply.dispatchKind rq = k at hk ⊢
  cases k <;> simp [apply.isKVKind, adminDispatchKind] at hk ⊢

/-- (#102 item 5) An auth query's entry leaves the rest image alone (`UserList` and `RoleList` are of `adminDispatchKind`,
the auth state kept: `kvEntryOn_query`). -/
theorem keepsRestE_query {m : EntryModel} {rq : apply.IRRModel} (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hq : apply.authQueryOk rq) : keepsRestE m := by
  refine ⟨ht, hd, rq, hdec, ?_, ?_, (authQueryOk_other rq hq).2.2.1, (authQueryOk_other rq hq).2.2.2.1, ?_, Or.inr hq⟩ <;>
  · intro hk
    have h := hq.1
    unfold apply.authQueryOf at h
    rw [hk] at h
    simp at h

/-- (I-L) **The steps of a normal entry at a link** (the installed writer's in `m1/WriterNormalLinked.lean`): the
entry's KV target read at the link (`srvNxT_entry`'s), and, for an entry that leaves the rest image alone
(`keepsRestE`), the skip (`skip_done_srv`'s) and the hook's close (`hookClose_srv`'s). -/
structure NormalLinkOps (links : ReadNames → Nat → GName → TLink GF) (qo : Option Qp := none) (loan : Bool := false) : Prop where
  move : ∀ (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName), lkMoveK γ (links γr k0 lw) iprop(True)
  nxT : ∀ (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendRead γw false -∗ applyThreadOpt γ qo st ={⊤}=∗
      lendRead γw false ∗ applyThreadOpt γ qo st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m]))
  skip : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i) (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i }
  close : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} {lg : Bool} {T : List w64} {X : apply.Outcome → Prop}
    (hk : keepsRestE m)
    (hid : apply.closeOk c rq log lg T X log → kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    -- (2026-12-14, #92 7705547907) not a lease-primary entry: the claim slot's identity move
    (hcl : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hrev : loan = true → crevOf γr.kv (A ++ [m]) = crevOf γr.kv A)
    (hTM : loan = true → ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗
      (hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗
        unbumpWit γw) -∗
      ∃ x : (srvApi.srvChan γ γw).X, (srvApi.srvChan (GF := GF) γ γw).I x ∗
        ((((srvApi.srvChan γ γw).I x ∗ ⌜apply.closeOk c rq log lg T X log⌝) ∨ ∃ pend,
          (srvApi.srvChan γ γw).O pend x ∗ ⌜apply.closeOk c rq log lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗
        batchLockInv γ TM ∗ (applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
          ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw))
  /-- (2026-12-14, #92 7705547907) a lease-primary entry's claim put: the batch lock's `½` and the thread's `⅜` of
  the claim at `c` join the link's slot and move to `c + 1` (`lpCl_link`'s `hput`). -/
  lpPut : ∀ (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hpA : uint.Z γr.raft.ai0 + A.length = uint.Z st.p)
    (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) (hnw : c + W64 1 ≠ c),
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ lendRead γw false -∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗
      applyThreadOpt γ qo { st with k := m.index, pending := true }
  /-- (2026-12-14, #92 7705547907) a lease-primary entry's close, the thread's `⅜` kept (`lpCl_link`'s `hclose`). -/
  lpClose : ∀ (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1)
    (row : MetaCI → IProp GF)
    (hrev : loan = true → crevOf γr.kv (A ++ [m]) = crevOf γr.kv A)
    (hTM : loan = true → ∀ mm, row mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ row mm)),
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ ∀ mm, row mm -∗ unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      row mm ∗ applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1)

theorem NormalLinkOps.advance {links : ReadNames → Nat → GName → TLink GF} {qo : Option Qp} {loan : Bool}
    (ops : NormalLinkOps links qo loan) (γ : ApplyNames) (γr : ReadNames) (k0 : Nat) (lw : GName)
    (s : ApplyState) (i : w64) :
    lkStep γ (links γr k0 lw) iprop(True) s { s with k := i } := by
  unfold lkStep
  iintro H
  icases ops.move γ γr k0 lw s i $$ H with ⟨-, HL⟩
  imodintro; iexact HL

/-- A rest-bucket write leaves the lease bucket (its writes are to `cluster`, `members` or `alarm`). -/
theorem restAfter_lookup_lease (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) :
    (apply.restAfter rq v3 r).bk.lookup mvcc.leaseName = r.bk.lookup mvcc.leaseName := by
  have hc : go!"cluster" ≠ mvcc.leaseName := by decide
  have hm : go!"members" ≠ mvcc.leaseName := by decide
  unfold apply.restAfter
  split
  · unfold apply.restSetVersion; split
    · simp only [apply.RestM.putIn]; rw [GMap.lookup_insert_ne _ _ hc]
    · rfl
  · split
    · unfold apply.restUpdateAttrs; split
      · rfl
      · split
        · simp only [apply.RestM.putIn]; rw [GMap.lookup_insert_ne _ _ hm]
        · rfl
    · unfold apply.restAlarmOf; split
      · split
        · unfold apply.restAlarm; exact GMap.lookup_insert_ne _ _ (by decide)
        · rfl
      · rfl

/-- (#89) **A rest-bucket write leaves the buckets outside its own** (`restWrBkts`). -/
theorem restAfter_lookup_off (rq : apply.IRRModel) (v3 : Bool) (r : apply.RestM) (n : GoString)
    (h : ¬ apply.restWrBkts rq n) : (apply.restAfter rq v3 r).bk.lookup n = r.bk.lookup n := by
  by_cases ha : apply.dispatchKind rq = .alarm
  · rw [apply.restWrBkts_alarm ha] at h
    obtain ⟨h1, h2⟩ := apply.dispatchKind_alarm_cluster ha
    unfold apply.restAfter
    rw [h1, h2]
    simp only
    unfold apply.restAlarmOf; split
    · split
      · unfold apply.restAlarm; exact GMap.lookup_insert_ne _ _ (fun e => h e.symm)
      · rfl
    · rfl
  · rw [apply.restWrBkts_cluster ha] at h
    have hc : go!"cluster" ≠ n := fun e => h (by
      subst e; unfold membership.clusterBkts membership.memberBkts; simp)
    have hm : go!"members" ≠ n := fun e => h (by
      subst e; unfold membership.clusterBkts membership.memberBkts; simp)
    unfold apply.restAfter
    split
    · unfold apply.restSetVersion; split
      · simp only [apply.RestM.putIn]; rw [GMap.lookup_insert_ne _ _ hc]
      · rfl
    · split
      · unfold apply.restUpdateAttrs; split
        · rfl
        · split
          · simp only [apply.RestM.putIn]; rw [GMap.lookup_insert_ne _ _ hm]
          · rfl
      · unfold apply.restAlarmOf; rw [if_neg (fun h' => ha h'.2)]

/-- The rest-bucket writes leave the lease bucket. -/
theorem restWrBkts_ne_lease (rq : apply.IRRModel) {n : GoString} (h : apply.restWrBkts rq n) : mvcc.leaseName ≠ n := by
  unfold apply.restWrBkts at h
  split at h
  · subst h; decide
  · rcases h with ((rfl | rfl) | rfl) <;> decide

/-- (I-L) **A cluster save that changed nothing in the leased image changed no bucket** of the image under it:
`restAfter` commutes with the lease records (`restAfter_restGrantT`) and leaves the lease bucket, which the records
alone write (`restLeasesWith_lookup_other`). -/
theorem restAfter_bk_of_leased {rq : apply.IRRModel} {v3 : Bool} {f : w64 → w64} {ids : List w64} {r : apply.RestM}
    (h : apply.restAfter rq v3 (apply.restLeasesWith f ids r) = apply.restLeasesWith f ids r) :
    (apply.restAfter rq v3 r).bk = r.bk := by
  rw [apply.restLeasesWith_comm (apply.restAfter rq v3) (apply.restAfter_restGrantT rq v3) f ids r] at h
  apply GMap.ext
  intro n
  by_cases hn : mvcc.leaseName = n
  · subst hn; exact restAfter_lookup_lease rq v3 r
  · rw [← restLeasesWith_lookup_other f ids _ n hn, h, restLeasesWith_lookup_other f ids _ n hn]

/-- (I-L; D67 lead 24; #89, 2026-12-24: an alarm request too) **The rest-bucket write of a normal entry at a link** (the installed writer's in
`m1/WriterNormalLinked.lean`, `writerCluster_close`): the one close of the request's buckets (`restWrBkts`) at the link's write
protocol `prs`, and the skip of a save that changed nothing (its rest image's buckets unchanged). -/
structure NormalClusterOps (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF) (qo : Option Qp := none) (loan : Bool := false) : Prop where
  close : ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.restWrRq rq)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index) (d : mvcc.KBReal) (f : w64 → w64) (ids : List w64)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0)
    (hTM : loan = true → ∀ mm, TM mm ⊢ batchWrites γw γ.ph.q γ.ph.m0.1 ∗ (batchWrites γw γ.ph.q γ.ph.m0.1 -∗ TM mm)),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ∗
      srvLatePub γw γr E ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
    backend.rbCloseS d.γB (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      (prs γr k0 γ.ph.ls) (apply.restWrBkts rq)
      (apply.restLeasesWith f ids (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk
      (apply.restAfter rq true
        (apply.restLeasesWith f ids (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)))).bk
  skip : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.restWrRq rq)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hbk : (apply.restAfter rq true (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0),
    inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
      srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i }

/-- The compaction hook chooses its own intermediate assertion. The caller
retains the same thread state before Apply and receives the same completed
state whether the hook lends the revision share or keeps it in the lock. -/
def NormalCmpOps (links : ReadNames → Nat → GName → TLink GF) (qo : Option Qp)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    (Chan : ApplyNames → GName → apply.KChan GF) : Prop :=
  ∀ (γ : ApplyNames) (TM : MetaCI → IProp GF) (γr : ReadNames) (lw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (A : List EntryModel) (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (d : mvcc.KBReal) (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (T : List w64)
    (hf : E.f ≠ func.nil) (hd : E.BkTie = srvBkTie d) (hpk : E.Pk d = batchLockInv γ TM)
    (hrd : γ.rd = true → γ.ph.bn = d.γB ∧ γ.ph.bP = d.P ∧ b = srvBeIface d.be)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (ht : m.typ = W32 0) (hne : m.data ≠ []) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hdec : apply.irrDecode m.data = some rq) (hcp : compactPropOk rq)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A),
    let Pre := iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit lw)
    let Post := iprop(applyThreadOpt γ qo ⟨m.index,m.index,m.index,false⟩ ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ unbumpWit lw)
    apply.bkWT d ∗ apply.bkRT d ∗ kvInv γr.raft γr.kv ∗ inv applyN (consInv γ TRow.triv (links γr k0 lw)) ∗
      srvLatePub lw γr E ∗ srvRLogLb γr.raft (A ++ [m]) ∗ HkS γ ci γr.raft.raft.cl TM lw #E.f ⊢
      |={⊤}=> ∃ Q : IProp GF, apply.bkToks true E (Chan γ lw) c rq log T (fun _ => True)
        Pre Q Post (kvClaim γr.kv A) apply.bkRd

/-- (I-L) **`specOn` at the calls whose names meet `P` and whose `v3` and entry data meet `F`** (the module
docstring). -/
def EtcdServer.applyEntryNormal.specOnF
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (P : ReadNames → Prop := fun _ => True)
    (F : Bool → List w8 → Prop := fun _ _ => True) (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl)
    (tk : Option (ApplyLeaseTicket GF) := none) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (e : Loc) (m : EntryModel) (st : ApplyState) (v3 : Bool) (x : apply.ApplyKV)
    (γr : ReadNames) (k0 : Nat) (ot : Option GName) (v : w64) (A : List EntryModel) (γa : auth.AuthNames)
    (sa : auth.AuthState) (A₀ : List EntryModel) (r : apply.RestM) (rt : w64),
  E.authMode = .on γa → rt ≠ W64 0 → srvBeTie E b → P γr → F v3 m.data →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      □ ciTripAt (Tripc γr.raft.raft.cl) γr.raft.raft.cl rt m.index ∗
      (if v3 then iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ entryWaitOk ρ E m ∗
        entryRegd ρ.wait ρ.ids m ot ∗ entryAt e m ∗ applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗
        srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ srvWT E ∗ srvFS s ∗
        ⧗ 1 ∗ apply.adminWTs E ∗ srvAppliedOwn γr v ∗ appliedLogAt γr v x.log ∗ committedAtLeast γr m.index ∗
        kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ srvRestM E γr k0 A ∗
        ⌜srvMemCover γr.raft γr.kv.c0 k0 A⌝ ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        ⌜uint.Z v = uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.kv.c0 < uint.Z m.index⌝ ∗
        ⌜uint.Z m.index = uint.Z v + 1⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
        (ciApplying ci m.index m.term ∗
          ⌜m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          ⌜uint.Z (ciEff γ st.k) + 1 = uint.Z m.index ∧ 1 ≤ uint.Z (ciEff γ st.k)⌝) ∗
        -- (C1's A1, 2026-10-28) the rights to issue tokens at the consistent index
        applyRights tk s γ E γr m.index (ciEff γ st.k))
      else iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkS) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) ∗ entryWaitOk ρ E m ∗ entryAt e m ∗ applyThreadOpt γ qo st ∗
        applyBackend γ ci b ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
        srvWT E ∗ srvFS s ∗ ⧗ 1 ∗ apply.adminWTs E ∗ committedAtLeast γr m.index ∗ srvRestRpM E γr A₀ r ∗
        srvRLogLb γr.raft A₀ ∗ ⌜m ∈ A₀⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧
          uint.Z m.index ≤ uint.Z (ciEff γ st.k) ∧ receiptBound GF ≤ 2 ^ 48 ∧ (x.chain = γr.kv.ch0 ∨ x.chain = .capped γr.kv.ch0) ∧
          -- (#102 item 11, 2026-12-22) a version request replayed: the backend, ahead of it, holds a cluster version
          (∀ k, k ∈ γr.raft.raft.cfg → (r.mem !! k).isSome = true) ∧ clusterVerReplay m r⌝)) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyEntryNormal"))
      (Val #e)) (Val #v3))
  {{ RET #(); applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvFS s ∗
      (if v3 then iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m])) ∗
        (ciApplying ci m.index m.term ∗
          ∃ eff : w64, applyThreadOpt γ qo ⟨m.index, m.index, eff, false⟩) ∗
        applyRights tk s γ E γr m.index m.index)
      else iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa (srvBeOwnLent s E ρ.lw) (Chan γ ρ.lw) ∗
          ⌜entryStep (W64 0) m false x x' out⌝) ∗
        srvRestRpM E γr A₀ (restEntryV2 m r) ∗ applyThreadOpt γ qo st)) }}

/-- (I-L) The calls of two filters are the calls of their disjunction. -/
theorem EtcdServer.applyEntryNormal.specOnF_or
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (P : ReadNames → Prop) (F G : Bool → List w8 → Prop)
    {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    (hF : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs P F qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch))
    (hG' : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs P G qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs P (fun v3 d => F v3 d ∨ G v3 d) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt hP hfg
  rcases hfg with h | h
  · exact hF s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt hP h
  · exact hG' s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt hP h

/-- (I-L) **`specOn` from a filter every call meets.** -/
theorem EtcdServer.applyEntryNormal.specOn_of_specOnF
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (F : Bool → List w8 → Prop) (hall : ∀ v3 d, F v3 d)
    {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    (h : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs (fun _ => True) F qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links prs qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt
  exact h s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt trivial (hall v3 m.data)

/-- (I-L) **`specOnF` from `specOn`**, at any filter. -/
theorem EtcdServer.applyEntryNormal.specOnF_of_specOn
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (P : ReadNames → Prop) (F : Bool → List w8 → Prop)
    {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF} {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    {TMsc : Cluster → TMFam GF} {TMsch : Cluster → ApplyNames → TMFam GF}
    (h : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links prs qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch)) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs P F qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt _ _
  exact h s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt

/-- (I-L) **`specOn` at the Stage 1 deployment's names** (codex-1's `specOnStage`, `m1/WriterStageLinked.lean`): the
installed writer's `hNormal` target, `specOnF` with `stageNames` and no filter on the entry. -/
abbrev EtcdServer.applyEntryNormal.specOnStage
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) : Prop :=
  EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs stageNames (fun _ _ => True) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan)

/-- The combined crash writer supports every lease mode in either auth configuration. -/
def crApplyNames (_γr : ReadNames) : Prop := True

abbrev EtcdServer.applyEntryNormal.specOnCr
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    (Chan : ApplyNames → GName → apply.KChan GF := srvApi.srvChan)
    (TMsch : Cluster → ApplyNames → TMFam GF := fun cl _ => TMsc cl) (tk : Option (ApplyLeaseTicket GF) := none) : Prop :=
  EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs crApplyNames (fun _ _ => True) qo CIPc Tripc HkS (TMsc := TMsc) (TMsch := TMsch) (Chan := Chan) (tk := tk)

end variants

end EtcdGrove
end Perennial
