/-
**The apply thread's KV ghost state** (unit T1, 2026-10-14; `notes/decisions.md`, "Put and Get as
persistent atomic updates linearized by raft"): the apply thread at the committed raft log `A`
(`kvApplied`: its KV log the model of `A`, certified) applies the next committed entry `m`. The
KV invariant keeps the committed log plain, so `m` is plain and the chain is the start's (auth
disabled): the log after `m` is the model's (`batchStep_plain`), whose certificate the apply
thread mints before applying `m` (`kv_applied_step`), as the store's write transaction asks of
its commit (`apply.certPre`, `kv_certPre`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelRestore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

/-! ## Pure facts of the model -/

/-- A request the backend does not write changes no log through any chain. -/
theorem chainLog_of_backendLog (lt : LeaseTable) (rq : apply.IRRModel) (log : mvcc.Log)
    (h : backendLog lt rq log = log) : ∀ c : apply.Chain, chainLog c rq lt log = log := by
  intro c
  induction c with
  | backend => simpa only [chainLog] using h
  | corrupt c ih => simp only [chainLog]; split <;> simp [ih]
  | capped c ih => simp only [chainLog]; split <;> simp [ih]
  | auth _ c ih => simp only [chainLog]; exact ih
  | quota c ih => simp only [chainLog]; exact ih

/-- An entry whose request changes no log through any chain keeps the model. -/
theorem kvEntry_of_chainLog (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq)
    (h : ∀ c : apply.Chain, chainLog c rq lt log = log) : kvEntry c₀ ch lt log m = log := by
  unfold kvEntry
  split
  · split
    · rfl
    · rw [hdec]
      simp only
      unfold dispatchLog
      split
      · rfl
      · split
        · exact h ch
        · rfl
  · rfl

/-- **A lease-free state has no lease's keys** (`leaseDels` is `[]`). -/
theorem leaseDels_leaseZero (s : List EtcdKv) (hs : mvcc.LeaseZero s) (id : w64) :
    mvcc.leaseDels s id = [] := by
  unfold mvcc.leaseDels mvcc.leaseDelKeys
  split
  · rfl
  · rename_i h0
    rw [List.filter_eq_nil_iff.2 (fun v hv => by
      rw [hs v hv]; simp only [decide_eq_true_eq]; exact fun e => h0 e.symm)]
    rfl

/-- The model's revocation deletes nothing of a lease-free state, `0` aside. -/
theorem revokeChanges_leaseZero (s : List EtcdKv) (hs : mvcc.LeaseZero s) (id : w64)
    (h0 : id ≠ W64 0) : revokeChanges s id = [] := by
  unfold revokeChanges
  rw [List.filter_eq_nil_iff.2 (fun v hv => by
    rw [hs v hv]; simp only [decide_eq_true_eq]; exact fun e => h0 e.symm)]
  rfl

/-- A revocation entry leaves a lease-free model's log, at a table without `0`. -/
theorem kvEntry_revoke (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq)
    (hr : apply.revokeKindOk rq) (hz : mvcc.LogNoLease log) (h0 : W64 0 ∉ lt.ids) :
    kvEntry c₀ ch lt log m = log := by
  have hs := mvcc.stateAfter_leaseZero _ hz
  have hb : backendLog lt rq log = log := by
    unfold backendLog
    rw [hr.1]
    dsimp only
    split
    · rename_i id _
      split
      · rename_i hm
        have : id ≠ W64 0 := fun e => h0 (e ▸ hm)
        rw [revokeChanges_leaseZero _ hs id this]; rfl
      · rfl
    · rfl
  have hc : ∀ c : apply.Chain, chainLog c rq lt log = log := by
    intro c
    induction c with
    | backend => exact hb
    | corrupt c ih => simp only [chainLog]; split <;> first | rfl | exact ih
    | capped c ih => simp only [chainLog]; split <;> first | rfl | exact ih
    | auth _ c ih => exact ih
    | quota c ih => exact ih
  unfold kvEntry
  split
  · split
    · rfl
    · simp only [hdec]
      unfold dispatchLog
      split
      · rfl
      · split
        · exact hc ch
        · rfl
  · rfl

/-- **An entry's model log is within the revision budget** when its request's premises hold
(`entryOk`: a put's or a delete's room for one more revision). -/
theorem kvEntry_len [GooseExts] (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (x : apply.ApplyKV)
    (m : EntryModel) {lm : lease.Mode} (hok : entryOk lm x m) (hl : x.log.length + 3 ≤ 2 ^ 63) :
    (kvEntry c₀ ch lt x.log m).length < 2 ^ 63 := by
  rcases kvEntry_grow c₀ ch lt x.log m with h | ⟨cs, h⟩
  · rw [h]; omega
  · rcases hok with hd | ⟨rq, hdec, -, hrq, -⟩
    · rw [kvEntry_nonwrite c₀ ch lt x.log m (Or.inl hd)] at h; simp at h
    · by_cases hk : writeKind (apply.dispatchKind rq)
      · rw [h, List.length_append, List.length_singleton]
        rcases hk with hk | hk | hk | hk | hk
        · have := hrq; simp only [apply.rqOk, hk, apply.putOk] at this; omega
        · cases ho : rq.deleteRange with
          | some o =>
            have := hrq; simp only [apply.rqOk, hk] at this
            have : apply.delOk x.log o := this o ho
            unfold apply.delOk at this; omega
          | none =>
            have hb : backendLog lt rq x.log = x.log := by
              unfold backendLog; rw [hk]; simp only [ho]
            rw [kvEntry_of_chainLog c₀ ch lt x.log m rq hdec
              (chainLog_of_backendLog lt rq x.log hb)] at h
            simp at h
        · cases ho : rq.txn with
          | some t =>
            omega
          | none =>
            have hb : backendLog lt rq x.log = x.log := by
              unfold backendLog; rw [hk]; simp only [ho]
            rw [kvEntry_of_chainLog c₀ ch lt x.log m rq hdec
              (chainLog_of_backendLog lt rq x.log hb)] at h
            simp at h
        · -- (the lease-grant stage) a grant writes no revision
          have hb : backendLog lt rq x.log = x.log := by
            unfold backendLog; rw [hk]
          rw [kvEntry_of_chainLog c₀ ch lt x.log m rq hdec
            (chainLog_of_backendLog lt rq x.log hb)] at h
          simp at h
        · -- (the lease-expiry plan's X7) a revocation: room for one revision (`putOk`)
          have hp := ((apply.rqOk_leaseRevoke _ _ _ hk).1 hrq).2.2
          unfold apply.putOk at hp; omega
      · have hnw : ∀ rq', apply.irrDecode m.data = some rq' →
            ¬ writeKind (apply.dispatchKind rq') := by
          intro rq' h'; rw [hdec] at h'; cases h'
          exact hk
        rw [kvEntry_nonwrite c₀ ch lt x.log m (Or.inr (Or.inr hnw))] at h; simp at h

/-- **A dispatched request's chain log is the entry's model log** (`v3`: above `c₀`). -/
theorem kvEntry_chainLog (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (log : mvcc.Log)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z c₀ < uint.Z m.index)
    (hg : apply.dispatchKind rq ≠ .leaseGrant) :
    chainLog ch rq lt log = kvEntry c₀ ch lt log m := by
  unfold kvEntry
  rw [if_pos ht, if_neg hd, hdec]
  simp only
  unfold dispatchLog
  rw [decide_eq_true hv]
  by_cases hk : writeKind (apply.dispatchKind rq)
  · have h1 : apply.preV3Kind (apply.dispatchKind rq) = false := by
      rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> rfl
    have h2 : apply.storeKind (apply.dispatchKind rq) = true := by
      rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> first | rfl | exact absurd hk hg
    simp [h1, h2]
  · have hn := chainLog_nonwrite rq lt log hk ch
    rw [hn]
    split <;> (try split) <;> simp [hn]

/-- `batchStep` from an entry step, at `v3` as the model's. -/
theorem batchStep_of_entryStep (c₀ : w64) {cl : w64} (m : EntryModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (ht : m.typ = W32 0) (hv : v3 = decide (uint.Z c₀ < uint.Z m.index))
    (h : entryStep cl m v3 x x' out) : batchStep c₀ cl m x x' := by
  unfold batchStep; rw [if_pos ht]; subst hv; exact ⟨out, h⟩

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The committed log is plain** (the KV invariant's: M2's apply side, a compaction in M2's scope
admitted), and the start's chain the base chain
with auth disabled. -/
theorem kv_log_plain (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) :
    ⊢ kvInvOff (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ B ={⊤}=∗
      ⌜plainLogM γk.lm B ∧ γk.ch0 = apply.alarmChain false false false⌝ := by
  iintro #Hinv #Hr #HB
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L B $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave %HBi := srvRLogLb_idx γ B $$ HB
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  refine ⟨srv_entry_transfer γ.ai0 B L (plainEntryM γk.lm) ?_ ?_ ?_ HBi Hp.2.2 Hok.1, Hok.2.2.2.1⟩
  · intro m m' he h ht hd rq hdec
    have h1 := congrArg LogEntry.type he
    have h2 := congrArg LogEntry.data he
    simp only [EntryModel.toLE] at h1 h2
    exact h (h1 ▸ ht) (h2 ▸ hd) rq (h2 ▸ hdec)
  · intro m _ hd _ h; exact absurd hd h
  · intro m ht _ h0; rw [ht] at h0; exact absurd h0 (by decide)

/-- **The start log is lease-free** (the lease-expiry plan's X7, the user's (a): `kvInvOff`'s). -/
theorem kv_log0_noLease (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ kvInvOff (GF := GF) γ γk ={⊤}=∗ ⌜mvcc.LogNoLease γk.log0⌝ := by
  iintro #Hinv
  iunfold kvInvOff at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.2.1.2

/-- The apply thread's KV ghost state gives its log's raft witness. -/
theorem kvAppliedL_nx (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) (l : mvcc.Log)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γk B) ∧
      txn.NoDupKeysPerRev (kvModel γk B)) :
    kvAppliedL (GF := GF) γ γk B l ⊢ kvNxOff γ γk l := by
  iintro H
  iunfold kvAppliedL at H
  icases H with ⟨#HB, -, -, %Hl⟩
  iunfold kvNxOff
  iexists B
  iframe HB
  ipureintro; subst Hl; exact ⟨rfl, hk⟩

/-- **The certificates `apply.Apply` asks of a plain entry's request** (`certPreV`): with `v3`,
every outcome's log is the entry's model log (auth disabled), which is certified (strict M1: the
chain's raft witness `E.Nx`, in the mode off `kvNxOff`). -/
theorem kv_certPre (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (hNx : E.Nx = kvNxOff γ γk) (c₀ : w64)
    (lt : LeaseTable) (x : apply.ApplyKV) (m : EntryModel) (rq : apply.IRRModel) (v3 : Bool)
    (hp : plainCover rq) (hoff : x.chain.kvExact = true) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : v3 = decide (uint.Z c₀ < uint.Z m.index)) :
    kvNxOff (GF := GF) γ γk (kvEntry c₀ x.chain lt x.log m) ∗ □ E.NxT (kvEntry c₀ x.chain lt x.log m) ⊢ apply.certPreV v3 E x.chain rq x.log := by
  iintro ⟨#Hc, #HcT⟩
  cases v3
  · simp only [apply.certPreV, Bool.false_eq_true, ↓reduceIte]; itrivial
  · have hv' : uint.Z c₀ < uint.Z m.index := of_decide_eq_true hv.symm
    simp only [apply.certPreV, ↓reduceIte]
    unfold apply.certPre
    imodintro
    iintro %oc %hs
    rcases chainStep_plain lt x.chain rq x.log oc hp hs with h | ⟨-, h⟩
    · rw [h, kvEntry_chainLog c₀ x.chain lt x.log m rq ht hd hdec hv'
        (fun hk => by unfold plainCover at hp; rw [hk] at hp; exact hp)]
      rw [hNx]
      isplitl []
      · iexact Hc
      · iexact HcT
    · rw [hoff] at h; cases h

/-- **The apply thread's compaction revision follows the model's** (`kvCrevEntry`) on an entry
plain in the cluster's mode: a compaction in M2's scope is neither skipped nor rejected
(`compactPropOk`), so `Apply` dispatches it; any other request leaves the revision. -/
theorem batchStep_crev (c₀ : w64) {cl : w64} (lm : lease.Mode) (m : EntryModel) (x x' : apply.ApplyKV)
    (hm : plainEntryM lm m) (h : batchStep c₀ cl m x x') :
    x'.crev = kvCrevEntry c₀ x.chain x.crev m := by
  unfold batchStep at h
  unfold kvCrevEntry
  by_cases ht : m.typ = W32 0
  · rw [if_pos ht] at h; rw [if_pos ht]
    obtain ⟨out, h⟩ := h
    unfold entryStep at h
    by_cases hd : m.data = []
    · rw [if_pos hd] at h; rw [if_pos hd, h.1]
    · rw [if_neg hd] at h; rw [if_neg hd]
      obtain ⟨rq, -, hdec, -, hst⟩ := h
      rw [hdec]
      have hok : apply.dispatchKind rq = .compaction → compactPropOk rq := by
        intro hk
        rcases hm ht hd rq hdec with hp | hc | hg | hr | hl | ha
        · exact absurd hk (plainReqL_nonCmp _ rq hp)
        · exact hc
        · rw [hg.2.1] at hk; cases hk
        · rw [hr.2.1] at hk; cases hk
        · exact absurd hk (primaryPropOk_nonCmp rq hl)
        · exact absurd hk (alarmPropOk_nonCmp rq ha)
      -- (ledger 2026-12-07) a revocation the claim skips: no compaction, the state kept
      by_cases hsk : apply.claimSkips cl rq (decide (uint.Z c₀ < uint.Z m.index))
      · have hk : apply.dispatchKind rq ≠ .compaction := by rw [hsk.2.1]; decide
        rw [(apply.applyStepCl_skip hsk hst).2]; exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm
      replace hst := apply.applyStep_of_Cl hsk hst
      cases out with
      | dispatched o skip => exact hst.2.2.2.2
      | skipped =>
        by_cases hk : apply.dispatchKind rq = .compaction
        · have h1 := (hok hk).2.1; have h2 := hst.1; rw [h1] at h2; cases h2
        · rw [hst.2]; exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm
      | rejected =>
        by_cases hk : apply.dispatchKind rq = .compaction
        · have h1 := (hok hk).2.2; have h2 := hst.1; rw [h1] at h2; cases h2
        · rw [hst.2]; exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm
  · rw [if_neg ht] at h; rw [if_neg ht, h]

/-- The next state's compaction revision is the model's after the entry (`kvApplied_next`'s
`hcr`). -/
theorem crevOf_batchStep (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (x x' : apply.ApplyKV) {lm : lease.Mode} {cl : w64} (hm : plainEntryM lm m) (h : batchStep γk.c0 cl m x x')
    (hch : x.chain = kvChainAt γk A) (hcr : x.crev = crevOf γk A) : x'.crev = crevOf γk (A ++ [m]) := by
  rw [batchStep_crev γk.c0 lm m x x' hm h, crevOf_snoc, hch, kvCrevEntry_chainAt, hcr]

/-- **The apply thread's step on the next committed entry `m`**: `m` plain in the cluster's mode
(M2's apply side: a compaction in M2's scope, in compaction mode), the chain the start's (auth
disabled), the log after `m` the model's, certified (`kv_cert_step`). (#90 step 2, ledger 2026-12-08) The
entry masked at the applied log's claim (`maskEntry`, as `kv_applied_step_on`'s): a claimed revocation a
later claim superseded leaves the log (the fold skips it, and so does the apply), now that the auth-off log
may attach keys to leases; and no longer the log's lease-freedom (`LogNoLease`), false at the revocable
mode. -/
theorem kv_applied_step (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (m : EntryModel) (x : apply.ApplyKV)
    (hlen : (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m).length < 2 ^ 63) :
    ⊢ srvKVInvsOff (GF := GF) E γr -∗ kvApplied γr.raft γr.kv A x -∗ srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainEntryM E.lm m ∧ x.chain = kvChainAt γr.kv A ∧
        γr.kv.ch0 = apply.alarmChain false false false ∧ x.crev = crevOf γr.kv A⌝ ∗
      kvAppliedL γr.raft γr.kv (A ++ [m])
        (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log (maskEntry γr.kv.c0 (kvClaim γr.kv A) m)) := by
  iintro #Hinvs Ha #Hlb
  iunfold srvKVInvsOff at Hinvs
  icases Hinvs with ⟨#HkI, #HcI, #HrI, -, -, -, %Hlg, -⟩
  iunfold kvApplied at Ha
  icases Ha with ⟨Ha, %Hch'⟩
  obtain ⟨Hch, Hcr⟩ := Hch'
  imod kv_log_plain γr.raft γr.kv (A ++ [m]) $$ HkI HrI Hlb with %Hpc
  obtain ⟨Hpl, Hch0⟩ := Hpc
  ihave %Hl : iprop(⌜x.log = kvModel γr.kv A⌝) $$ [Ha]
  · iunfold kvAppliedL at Ha; icases Ha with ⟨-, -, -, %h⟩; ipureintro; exact h
  have hplA : plainLogM γr.kv.lm A := fun m' hm' => Hpl m' (List.mem_append_left _ hm')
  have hl' : kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log (maskEntry γr.kv.c0 (kvClaim γr.kv A) m) =
      kvModel γr.kv (A ++ [m]) := by
    by_cases hs : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m
    · -- (lease timing S5 stage B, claim tie step 1, ledger 2026-12-07) a claimed revocation a later claim
      -- superseded: the model skips it, and the masked entry has no data
      have hm : maskEntry γr.kv.c0 (kvClaim γr.kv A) m = { m with data := [] } := by
        unfold maskEntry; rw [if_pos hs]
      rw [hm, kvEntry_nonwrite _ _ _ _ { m with data := [] } (Or.inl rfl), Hl]
      unfold kvModel
      rw [kvFold_snoc_mask, if_pos hs]
    -- (#89 step 3 P3) the chain after `A` (capped while `NOSPACE` is raised) is the start chain over the
    -- entry as the fold sees it
    have hs0 := hs; unfold kvClaim at hs0
    rw [maskEntry_of_not hs, Hch, kvEntry_chainAt, Hl, kvModel_offM γr.kv A hplA, kvLeases_offM γr.kv A hplA,
      kvModel_offM γr.kv _ Hpl, kvMask_snoc, maskEntry_of_not hs0, kvRaftOf_snoc]
  have hlenM : (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log
      (maskEntry γr.kv.c0 (kvClaim γr.kv A) m)).length < 2 ^ 63 := by
    unfold maskEntry
    split
    · rw [kvEntry_nonwrite _ _ _ _ { m with data := [] } (Or.inl rfl)]
      rcases kvEntry_grow γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m with h | ⟨cs, h⟩ <;> rw [h] at hlen <;>
        (try simp only [List.length_append, List.length_singleton] at hlen) <;> omega
    · exact hlen
  imod kv_cert_step γr.raft γr.kv ⊤ (fun _ _ => CoPset.mem_full) A m x.log _ hl'
    (kvEntry_grow γr.kv.c0 x.chain _ x.log _) hlenM $$ HcI Ha Hlb with Ha
  imodintro
  iframe Ha
  ipureintro
  exact ⟨Hlg ▸ Hpl m (by simp), Hch, Hch0, Hcr⟩

/-- `kv_applied_step` at an entry the fold does not mask (`kv_applied_step_on_ns`'s): the entry's own step. -/
theorem kv_applied_step_ns (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (m : EntryModel) (x : apply.ApplyKV)
    (hlen : (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m).length < 2 ^ 63)
    (hns : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m) :
    ⊢ srvKVInvsOff (GF := GF) E γr -∗ kvApplied γr.raft γr.kv A x -∗ srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainEntryM E.lm m ∧ x.chain = kvChainAt γr.kv A ∧
        γr.kv.ch0 = apply.alarmChain false false false ∧ x.crev = crevOf γr.kv A⌝ ∗
      kvAppliedL γr.raft γr.kv (A ++ [m]) (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m) := by
  iintro #Hinvs Ha #Hlb
  imod kv_applied_step E γr A m x hlen $$ Hinvs Ha Hlb with ⟨%Hp, Ha⟩
  irevert Ha
  rw [maskEntry_of_not hns]
  iintro Ha
  imodintro
  iframe Ha
  ipureintro; exact Hp

/-- The apply thread's KV log is the model of its applied raft log (unit W-M3: for the result's
tie, `entryWit`). -/
theorem kvApplied_log (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (x : apply.ApplyKV) :
    kvApplied (GF := GF) γ γk A x ⊢ kvApplied γ γk A x ∗ ⌜x.log = kvModel γk A⌝ := by
  iintro H
  iunfold kvApplied at H
  icases H with ⟨H, %Hch⟩
  iunfold kvAppliedL at H
  icases H with ⟨#HB, Hhi, #Hc, %Hl⟩
  isplitl
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HB Hhi Hc
    ipureintro; exact ⟨Hl, Hch⟩
  · ipureintro; exact Hl

/-- A namespace `nroot.@x` inside `⊤` without two other ones. -/
theorem mask_ndot_ne2 (x y z : String) (hxy : x ≠ y) (hxz : x ≠ z) :
    (↑(nroot.@x) : CoPset) ⊆ (⊤ \ ↑(nroot.@y)) \ ↑(nroot.@z) :=
  Perennial.mask_ndot_ne2 nroot x y z hxy hxz

/-- **A certified log is below the committed KV state** (unit W-M3): the state `σ` of a holder of
`etcdKV` is the state of the committed raft log's model (the KV invariant's other half), and a
log the server certified (strict M1: its raft witness `kvNxOff`, until then mvcc's `certOk` at the
KV's names, through `kv_cert_read`) is the model of a committed raft prefix, so its length is at
most `σ`'s revision and one. Any mask without the three invariants' namespaces (a client's invariant
holding `etcdKV` open: `nroot.@x`). -/
theorem kv_cert_floor (γ : ServerRaftNames) (γk : KVNames)
    (x : String) (hx1 : x ≠ "server_kv") (hx3 : x ≠ "raft_commit") (l : mvcc.Log) (σ : KVState) :
    ⊢ kvInvOff (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ kvNxOff γ γk l -∗
      etcdKV γk σ ={⊤ \ ↑(nroot.@x)}=∗ etcdKV γk σ ∗ ⌜l.length ≤ σ.rev + 1⌝ := by
  have hk : (↑kvN : CoPset) ⊆ ⊤ \ ↑(nroot.@x) := mask_ndot_ne' nroot "server_kv" x (Ne.symm hx1)
  have hr0 : (↑srvRaftN : CoPset) ⊆ (⊤ \ ↑(nroot.@x)) \ ↑kvN :=
    mask_ndot_ne2 "raft_commit" x "server_kv" (Ne.symm hx3) (by decide)
  have hr : (↑srvRaftN : CoPset) ⊆ (⊤ \ ↑(nroot.@x)) \ ↑kvMainN :=
    fun p hp => kvN_diff_main _ p (hr0 p hp)
  iintro #HkI #HrI #Hc Hσ
  ihave #HkI' := HkI
  iunfold kvInvOff at HkI'
  icases HkI' with ⟨#HkI', -⟩
  have HkvM := kvMainN_sub
  iinv HkI' with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ', %Hok', #Hw, HG⟩
  iunfold etcdKV at Hσ
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ' Hσ
  ihave Hp : iprop(|={(⊤ \ ↑(nroot.@x)) \ ↑kvMainN}=> srvRLog γ L ∗
      ⌜l.length ≤ (kvModel γk L).length⌝) $$ [HL Hc]
  · iunfold kvNxOff at Hc
    icases Hc with ⟨%A, #HA, %hA⟩
    obtain ⟨hA, -⟩ := hA
    imod srvRLog_lb γ ((⊤ \ ↑(nroot.@x)) \ ↑kvMainN) hr L A $$ HrI HL HA with ⟨HL, %Hp⟩
    ihave %HAi := srvRLogLb_idx γ A $$ HA
    obtain ⟨A', HA'L, HAA'⟩ := srv_eqv_prefix γ A L HAi Hp.1 Hp.2.1 Hp.2.2
    imodintro; iframe HL; ipureintro
    have := (kvModel_prefix γk A' L HA'L).length_le
    have he := (kvModel_eqv γ γk A A' HAA' Hok'.2.2.1).1
    rw [← hA, he]; exact this
  imod Hp with ⟨HL, %Hle⟩
  imod Hclose $$ [HL Hσ' HG] with -
  · inext; iexists L; iframe HL Hσ' Hw HG; ipureintro; exact Hok'
  imodintro
  iunfold etcdKV
  iframe Hσ
  ipureintro
  rw [← Hag]
  simp only [kvModelSt, kvStateOf_rev, kvStateOf_kvs]
  omega

/-- The certificate in the apply thread's KV ghost state. -/
theorem kvAppliedL_cert (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) (l : mvcc.Log) :
    kvAppliedL (GF := GF) γ γk B l ⊢ kvAppliedL γ γk B l ∗ kvCert γk l := by
  iintro H
  iunfold kvAppliedL at H
  icases H with ⟨#HB, Hhi, #Hc, %Hl⟩
  iframe Hc
  iunfold kvAppliedL
  iframe HB Hhi Hc
  ipureintro; exact Hl

/-- **After the entry**: the apply thread's KV ghost state at the next state `x'` (its log the
model's, the chain the log's alarms give, `kvChainAt`), and the applied log's raft log for the read side
(`kvLogAt`, at the entry's index). -/
theorem kvApplied_next (γr : ReadNames) (A : List EntryModel) (m : EntryModel)
    (x x' : apply.ApplyKV) (i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length + 1)
    (hl : x'.log = kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m)
    (hc : x'.chain = kvChainAt γr.kv (A ++ [m]))
    (hcr : x'.crev = crevOf γr.kv (A ++ [m])) :
    kvAppliedL (GF := GF) γr.raft γr.kv (A ++ [m]) (kvEntry γr.kv.c0 x.chain (kvLeases γr.kv A) x.log m) ⊢
      kvApplied γr.raft γr.kv (A ++ [m]) x' ∗ kvLogAt γr i x'.log := by
  rw [← hl]
  iintro H
  iunfold kvAppliedL at H
  icases H with ⟨#HB, Hhi, #Hc, %Hl⟩
  isplitl [Hhi]
  · iunfold kvApplied
    iunfold kvAppliedL
    iframe HB Hhi Hc
    ipureintro; exact ⟨Hl, hc, hcr⟩
  iunfold kvLogAt
  iexists A ++ [m]
  iframe HB
  ipureintro
  refine ⟨?_, Hl⟩
  simp only [List.length_append, List.length_singleton]
  push_cast
  omega

end lemmas

end EtcdGrove
end Perennial
