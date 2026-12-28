/-
**The apply thread's entry with auth on: the facts `applyEntryNormal.specOn` needs** (the auth
plan's E3o, 2026-10-27). Lean-first (no Rocq counterpart).

- `entryOkOn`: the entry's premise in the mode `on` (`entryOk`'s, with an admitted admin request,
  `adminKindOk`, beside the requests `rqOk` admits);
- `kvEntryOn_below`: an entry at or below the start's consistent index (replayed, `v3` false)
  leaves the mode-`on` model's state;
- `kvApplied_nextOn`: after the entry, the apply thread's ghost state at the next state and the
  applied log the mode-`on` model's (`kvLogAtM`, for `applied_predepositM`): `kvApplied_next`'s
  counterpart;
- `srvRest_admin`: an admin entry leaves the rest buckets (`restAfter_other`);
- `srvAuthApplyResB_open`: the apply thread's auth row with auth on, opened: the authority at a
  history whose latest state is the model's, the write token and the admin share, with the facts
  an entry's application uses, and the row back at any later history;
- `srv_uberAuthStepsL_at`: the uber-applier's latest-state admin triples at the opened row's write
  token (`srv_uberAuthStepsL_on`'s, without giving the row back).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyTieOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyKVCore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open mvcc.api (MvccReachable)

section pure
variable [GooseExts]

/-- **An entry's premise in the auth mode `on`** (`entryOk`'s): no data, or data of at most `2 ^ 27` bytes decoding to a
request with an id that `rqOk` admits at the apply thread's log or an admitted admin request
(`adminKindOk`) or auth query (`authQueryOk`), dispatchable on the apply thread's chain; (auth-lease S3a) `rqOk` at the lease mode. -/
def entryOkOn (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel) : Prop :=
  m.data = [] ∨ ∃ rq, apply.irrDecodeLe m.data rq ∧ (∃ id, apply.irrId rq = some id) ∧
    (apply.rqOk lm x.log rq ∨ apply.adminKindOk rq ∨ apply.authQueryOk rq) ∧ apply.dispatchOk x.chain.authOn rq

/-- **An entry's premise in the mode `on`** (the auth-mode merge's step 1, 2026-10-29): `entryOk`
off, `entryOkOn` on; off, in a cluster that grants leases or not (`lg`, the lease-grant stage's
§2.8; auth on is a cluster that grants none). -/
def entryOkM (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel) : Prop :=
  entryOkOn lm x m


theorem entryOkM_true (lm : lease.Mode) (x : apply.ApplyKV) (m : EntryModel) :
    entryOkM lm x m = entryOkOn lm x m :=
  rfl

theorem latestOk_all (M : auth.AuthMode) (hs : List auth.AuthState) (P : auth.AuthState → Prop)
    (h : ∀ stl, P stl) : apply.latestOk M hs P := by
  cases M with
  | on γa => intro stl _; exact h stl
  | offN _ => trivial
  | any => trivial

/-- **An entry at or below the start's consistent index leaves the mode-`on` model's state**
(replayed: `dispatch` runs with `v3` false, `dispatchLog`'s first case). -/
theorem kvEntryOn_below (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (hv : ¬ uint.Z c₀ < uint.Z m.index) : kvEntryOn c₀ ch s m = s := by
  have hk : kvEntry c₀ ch s.2.2 s.2.1 m = s.2.1 := by
    unfold kvEntry
    split
    · split
      · rfl
      · split
        · unfold dispatchLog
          rw [if_pos (Or.inr (by simp [hv]))]
        · rfl
    · rfl
  have hl : kvTable c₀ ch s.2.2 m = s.2.2 := by
    unfold kvTable
    split
    · split
      · rfl
      · split
        · unfold dispatchTable
          rw [if_pos (Or.inr (by simp [hv]))]
        · rfl
    · rfl
  unfold kvEntryOn
  split
  · split
    · split
      · rfl
      · rw [if_neg (fun h => hv h.1)]
        split
        · rfl
        · rw [hk, hl]
    · rfl
  · rw [hk, hl]

/-- An admin request is not a revocation (the lease-expiry plan's X6). -/
theorem adminKindOk_nonRevoke (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.dispatchKind rq ≠ .leaseRevoke := by
  intro hk
  unfold apply.adminKindOk at h
  rw [hk] at h
  exact h

/-- An admin request is not a lease-primary claim (the claim tie's ghost: an admin entry keeps the
claim, `apply.claimNext_other`). -/
theorem adminKindOk_nonPrimary (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.dispatchKind rq ≠ .leasePrimary := by
  intro hk
  unfold apply.adminKindOk at h
  rw [hk] at h
  exact h

/-- An admitted admin request sets neither cluster field (`dispatchKind` tries them first). -/
theorem adminKindOk_noCluster (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    rq.clusterVersionSet = none ∧ rq.clusterMemberAttrSet = none := by
  unfold apply.adminKindOk apply.dispatchKind at h
  constructor
  · cases hc : rq.clusterVersionSet with
    | none => rfl
    | some _ => simp [hc] at h
  · cases hc : rq.clusterMemberAttrSet with
    | none => rfl
    | some _ =>
      cases hv : rq.clusterVersionSet <;> simp [hc, hv] at h

/-- **An admitted admin request's `apply.Apply`, with either `v3`, keeps the KV log and the chain**
(`applyStep_admin_keep`'s, any `v3`). -/
theorem applyStep_admin_keepV (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (hk : apply.adminKindOk rq) (h : apply.applyStep rq v3 x x' out) :
    x'.log = x.log ∧ x'.chain = x.chain := by
  cases v3 with
  | true => exact applyStep_admin_keep rq x x' out hk h
  | false =>
    cases out with
    | skipped => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | rejected => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | dispatched o b =>
      obtain ⟨-, hd, hl, hc⟩ := h
      unfold apply.dispatchStep at hd
      rw [if_pos (Or.inr rfl)] at hd
      subst hd
      refine ⟨hl, ?_⟩
      rcases hc with hc | ⟨h, -⟩
      · exact hc
      · cases h

/-- An admitted admin request writes nothing to the KV. -/
theorem adminKindOk_nonwrite (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    ¬ writeKind (apply.dispatchKind rq) := by
  unfold apply.adminKindOk at h
  split at h <;> rename_i hk <;> simp_all [writeKind]

/-- **The mode-`on` model's log after an entry is within the revision budget** (`kvEntry_len`'s,
with `entryOkOn`: an admin request writes nothing). -/
theorem kvEntryOn_len (c₀ : w64) (ch : apply.Chain) (st : auth.AuthState) (x : apply.ApplyKV)
    (lt : LeaseTable) {lm : lease.Mode}
    (m : EntryModel) (hok : entryOkOn lm x m) (hl : x.log.length + 3 ≤ 2 ^ 63) :
    (kvEntryOn c₀ ch (st, x.log, lt) m).2.1.length < 2 ^ 63 := by
  have hk : (kvEntry c₀ ch lt x.log m).length < 2 ^ 63 := by
    rcases hok with hd | ⟨rq, ⟨hdec, -⟩, hid, hrq | hadm, hdk⟩
    · exact kvEntry_len c₀ ch lt x m (lm := lm) (Or.inl hd) hl
    · exact kvEntry_len c₀ ch lt x m (Or.inr ⟨rq, hdec, hid, hrq, hdk⟩) hl
    · rw [kvEntry_nonwrite c₀ ch lt x.log m (Or.inr (Or.inr (fun rq' h => by
        rw [hdec] at h; cases h; exact hadm.elim (adminKindOk_nonwrite rq) (fun hq => (authQueryOk_other rq hq).1))))]
      omega
  unfold kvEntryOn
  split
  · split
    · split
      · simp only; omega
      · split
        · simp only; omega
        · split
          · simp only; omega
          · exact hk
    · simp only; omega
  · exact hk

/-- The inner chain with auth on (quota over the backend) never answers the auth layer's
rejection. -/
theorem chainStep_quota_not_auth (rq : apply.IRRModel) (log : mvcc.Log) (o : apply.Outcome)
    (h : apply.chainStep apply.backendStep (.quota .backend) rq log o) :
    o ≠ .rejected .auth := by
  rintro rfl
  rcases h with h | ⟨-, l, -, h⟩
  · simp only [apply.chainStep, apply.backendStep] at h
    split at h <;> simp_all
  · cases h

/-- **The auth layer's verdict is the model's** (`authTie`, for the waiter): a request of a kind the
auth layer checks (`authKVKind`: a KV request or a revocation), dispatched to an outcome decided at the
latest state `st` of `hs` (`kvOutL`, `apply.Apply.kvSpecL`'s post), on its own permissions: the
auth layer's rejection exactly when `st` does not grant it at the log's lease items
(`kvGrantedL`; auth-lease S3a2 §4a (b): no `plainCover`); (auth-lease S3b) and the outcome lease-exact
at the model's table `lt`, or the request without a lease part (`hex`: the KV arm's `kvOn_after_kv`
premise, a revocation's by `leaseExactL`'s `True`). -/
theorem authTie_of_kvOutL (γa : auth.AuthNames) (hs : List auth.AuthState) (st : auth.AuthState)
    (hl : hs.getLast? = some st) (rq : apply.IRRModel) (log : mvcc.Log) (lt : LeaseTable)
    (out : apply.ApplyOut)
    (h : ∀ o b, out = .dispatched o b →
      apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq log o)
    (hex : ∀ o b, out = .dispatched o b → plainCover rq ∨ apply.leaseExactL lt.ids rq log o) :
    authTie st log lt rq out := by
  intro _ _ o skip hout
  refine and_assoc.1 ⟨?_, hex o skip hout⟩
  rcases kvGrantedL_of_kvOutL γa hs st hl _ rq log o (h o skip hout) with ⟨rfl, hr⟩ | ⟨hc, hg⟩
  · exact ⟨fun _ => hr, fun _ => Or.inl rfl⟩
  · exact ⟨fun hr => absurd hr (chainStep_quota_not_auth rq log o hc), fun hn => absurd hg hn⟩

/-- A revocation's outcome is lease-exact at any table (`leaseExactL` reads only puts and
transactions). -/
theorem leaseExact_revoke (rq : apply.IRRModel) (hk : apply.dispatchKind rq = .leaseRevoke)
    (ids : List w64) (log : mvcc.Log) (o : apply.Outcome) : plainCover rq ∨ apply.leaseExactL ids rq log o := by
  right; unfold apply.leaseExactL; rw [hk]; trivial

/-- (Lease timing S5 stage B, ledger 2026-12-08) A claimed revocation a claim skips has its verdict tied
vacuously (`authTie` is of claim-0 requests). -/
theorem authTie_skip (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable) (rq : apply.IRRModel)
    (out : apply.ApplyOut) {cl : w64} {v3 : Bool} (hsk : apply.claimSkips cl rq v3) :
    authTie st lb lt rq out :=
  fun _ h0 => absurd h0 hsk.2.2.1

/-- A request of a kind the auth layer does not check has its verdict tied vacuously. -/
theorem authTie_nonAuthKV (st : auth.AuthState) (lb : mvcc.Log) (lt : LeaseTable) (rq : apply.IRRModel)
    (out : apply.ApplyOut) (hk : apply.authKVKind (apply.dispatchKind rq) = false) :
    authTie st lb lt rq out := by
  intro h; rw [hk] at h; cases h

theorem ite_eq_iff_or {α : Sort _} {c : Prop} [Decidable c] {a b k : α} :
    (if c then a else b) = k ↔ (c ∧ a = k) ∨ (¬c ∧ b = k) := by
  by_cases h : c <;> simp [h]

/-- The field `dispatchKind` dispatches on is set. -/
theorem dispatchKind_field (rq : apply.IRRModel) :
    (apply.dispatchKind rq = .authUserAdd → rq.authUserAdd.isSome = true) ∧
    (apply.dispatchKind rq = .authRoleAdd → rq.authRoleAdd.isSome = true) ∧
    (apply.dispatchKind rq = .authUserGrantRole → rq.authUserGrantRole.isSome = true) ∧
    (apply.dispatchKind rq = .authRoleGrantPermission →
      rq.authRoleGrantPermission.isSome = true) ∧
    (apply.dispatchKind rq = .authEnable → rq.authEnable = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hd <;>
    simp only [apply.dispatchKind, ite_eq_iff_or, reduceCtorEq,
      _root_.and_false, _root_.false_or, _root_.or_false] at hd <;>
    repeat (first | assumption | obtain ⟨_, hd⟩ := hd)

/-- **An admitted admin request needs the admin permission.** -/
theorem adminKindOk_needAdmin (rq : apply.IRRModel) (h : apply.adminKindOk rq)
    (ha : apply.dispatchKind rq ≠ .authenticate) :
    apply.needAdminPermission rq = true := by
  apply needAdminPermission_of_adminDispatchKind
  unfold apply.adminKindOk at h
  split at h <;> rename_i heq <;> simp_all [adminDispatchKind]

/-- The floor of a request that is no KV write holds trivially. -/
theorem applyFloorOk_nonFloor (rq : apply.IRRModel) (v3 : Bool) (F log : mvcc.Log)
    (out : apply.ApplyOut) (hk : apply.isFloorKind (apply.dispatchKind rq) = false) :
    apply.applyFloorOk rq v3 F log out := by
  cases out with
  | dispatched o b => intro _ h; rw [hk] at h; cases h
  | _ => trivial

/-- An admitted admin request is of no kind the plain log admits (`putgetKind`). -/
theorem adminKindOk_notPutget (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    ¬ putgetKind (apply.dispatchKind rq) := by
  unfold apply.adminKindOk at h
  split at h <;> rename_i hk <;> simp_all [putgetKind]

/-- **An entry that neither writes nor takes an admin step leaves the mode-`on` model's state**
(a cluster request, `kvEntry_nonwrite`). -/
theorem kvEntryOn_keep (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hna : apply.needAdminPermission rq = false)
    (hw : ¬ writeKind (apply.dispatchKind rq)) : kvEntryOn c₀ ch s m = s := by
  have hw' : m.data = [] ∨ m.typ ≠ W32 0 ∨ ∀ rq', apply.irrDecode m.data = some rq' →
      ¬ writeKind (apply.dispatchKind rq') :=
    Or.inr (Or.inr (fun rq' h => by rw [hdec] at h; cases h; exact hw))
  have hk : kvEntry c₀ ch s.2.2 s.2.1 m = s.2.1 := kvEntry_nonwrite c₀ ch s.2.2 s.2.1 m hw'
  have hl : kvTable c₀ ch s.2.2 m = s.2.2 := kvTable_nonwrite c₀ ch s.2.2 m hw'
  have hnk := adminDispatchKind_of_needAdmin_false rq hna
  unfold kvEntryOn
  rw [if_pos ⟨ht, hd⟩, hdec]
  simp only [hna, hnk, Bool.false_eq_true, _root_.false_and, _root_.and_false, ↓reduceIte]
  split
  · rfl
  · rw [hk, hl]

/-- An admitted admin request is no KV request and takes no floor. -/
theorem adminKindOk_kinds (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.isKVKind (apply.dispatchKind rq) = false ∧
      apply.isFloorKind (apply.dispatchKind rq) = false := by
  unfold apply.adminKindOk at h
  split at h <;> rename_i hk <;> simp_all [apply.isKVKind, apply.isFloorKind]

/-- A plain request's kind: no admin permission needed (`plainCover`). -/
theorem plainCover_needAdmin (rq : apply.IRRModel) (hp : plainCover rq)
    (hk : putgetKind (apply.dispatchKind rq)) : apply.needAdminPermission rq = false := by
  unfold plainCover at hp
  unfold putgetKind at hk
  rcases hk with h | h | h | h | h <;> rw [h] at hp <;> simp only at hp <;>
    first | exact hp.2.1 | exact hp.2

/-- A plain request of no KV kind (a cluster request) is no write and takes no floor. -/
theorem putget_nonKV (k : apply.ReqKind) (h1 : putgetKind k) (h2 : apply.isKVKind k = false) :
    ¬ writeKind k ∧ apply.isFloorKind k = false := by
  unfold putgetKind at h1
  rcases h1 with h | h | h | h | h <;> subst h <;> simp_all [writeKind, apply.isKVKind, apply.isFloorKind]

/-- **A plain request that writes nothing keeps the log and the chain** (any `v3`). -/
theorem applyStep_keep (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (hp : plainCover rq) (hw : ¬ writeKind (apply.dispatchKind rq))
    (h : apply.applyStep rq v3 x x' out) : x'.log = x.log ∧ x'.chain = x.chain := by
  obtain ⟨hc, hl⟩ := applyStep_plain [] rq v3 x x' out hp h
  refine ⟨?_, hc⟩
  rcases hl with hl | ⟨-, hl⟩
  · rw [hl]
    unfold dispatchLog
    split
    · rfl
    · split
      · exact chainLog_nonwrite rq [] x.log hw x.chain
      · rfl
  · exact hl

/-- **A plain request replayed (`v3` false) keeps the log and the chain.** -/
theorem applyStep_plain_false (rq : apply.IRRModel) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (hp : plainCover rq) (h : apply.applyStep rq false x x' out) :
    x'.log = x.log ∧ x'.chain = x.chain := by
  obtain ⟨hc, hl⟩ := applyStep_plain [] rq false x x' out hp h
  refine ⟨?_, hc⟩
  rcases hl with hl | ⟨-, hl⟩
  · rw [hl]; unfold dispatchLog; rw [if_pos (Or.inr rfl)]
  · exact hl

/-- An entry with no data leaves the mode-`on` model's state. -/
theorem kvEntryOn_nodata (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (hd : m.data = []) : kvEntryOn c₀ ch s m = s := by
  unfold kvEntryOn
  rw [if_neg (fun h => h.2 hd), kvEntry_nonwrite c₀ ch s.2.2 s.2.1 m (Or.inl hd),
    kvTable_nonwrite c₀ ch s.2.2 m (Or.inl hd)]


/-- **An entry's premise in the mode `on` at a small log, from its shape** (`entryOk_of_shape`'s, for
the apply loop with auth on): a plain request's as there, an admitted admin request's from the
chain's mode (`authEnable` dispatchable only with auth on). -/
theorem entryOkOn_of_shape {lm : lease.Mode} (x : apply.ApplyKV) (m : EntryModel)
    (hs : entryShapeOn lm m)
    (ht : m.typ = W32 0) (hl : x.log.length ≤ mvcc.logCh x.log + 2)
    (hc : mvcc.logCh x.log < 2 ^ 48) (ha : x.chain.authOn = true) (hk : entryPutsOk m) :
    entryOkOn lm x m := by
  rcases hs.1 ht with hd | ⟨rq, hdec, hid, hsh⟩
  · exact Or.inl hd
  · by_cases hdn : m.data = []
    · exact Or.inl hdn
    refine Or.inr ⟨rq, ⟨hdec, (hk ht hdn).1⟩, hid, ?_⟩
    rcases hsh with hsh | hadm
    · exact ⟨Or.inl (hsh.2 x.log (rqSmall_of_small x.log rq hl hc (entryPutsOk_fits hk ht hdn hdec))), hsh.1 _⟩
    · refine ⟨Or.inr hadm, ?_, fun _ => ha⟩
      intro h
      rcases hadm with hadm | hq
      · unfold apply.adminKindOk at hadm; rw [h] at hadm; exact hadm
      · have h' := hq.1; unfold apply.authQueryOf at h'; rw [h] at h'; simp at h'


/-- A conf change leaves the mode-`on` model's state. -/
theorem kvEntryOn_cc (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (ht : m.typ ≠ W32 0) : kvEntryOn c₀ ch s m = s := by
  unfold kvEntryOn
  rw [if_neg (fun h => ht h.1), kvEntry_nonwrite c₀ ch s.2.2 s.2.1 m (Or.inr (Or.inl ht)),
    kvTable_nonwrite c₀ ch s.2.2 m (Or.inr (Or.inl ht))]

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The applied logs grow with the index, in the mode** (`appliedMono_of_inv`'s). -/
theorem appliedMono_of_invM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    srvAppliedInvM (GF := GF) s E γr ⊢ appliedMono γr := by
  iintro #Hinv
  iunfold appliedMono
  iintro !> %i %j %L1 %L2 %hij #H1 #H2
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave %Hm1 : iprop(⌜M.lookup i = some L1⌝) $$ [HM]
  · iunfold appliedLogAt at H1
    iapply ghost_map_lookup $$ HM H1
  ihave %Hm2 : iprop(⌜M.lookup j = some L2⌝) $$ [HM]
  · iunfold appliedLogAt at H2
    iapply ghost_map_lookup $$ HM H2
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, v, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imodintro
  ipureintro
  exact HMk.2.2 i j L1 L2 Hm1 Hm2 hij

/-- **A write's witness gives the server's boot evidence** (#102 item 6, 2026-12-22): the applied index is at least the
bootstrap log's length. The witness's log is one of the applied index's invariant's, whose keys are at most the
applied index, or one past it while an entry's result is out and `setAppliedIndex` has not run yet
(`server.go`'s `apply`: `applyEntryNormal`, then `setAppliedIndex`), and the witness's index is past the bootstrap log. -/
theorem appliedWit_boot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (log : mvcc.Log) :
    srvAppliedInvM (GF := GF) s E γr ∗ appliedWit γr log ⊢ |={⊤}=>
      ∃ v : w64, appliedAtLeast γr v ∗ ⌜γr.raft.raft.boot.length ≤ uint.nat v⌝ := by
  iintro ⟨#Hinv, #Hwit⟩
  iunfold appliedWit at Hwit
  icases Hwit with ⟨%i, -, #H1, -, %hi⟩
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v, %L, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HL, >#Hc, >#Hkl, >Hfl⟩
  ihave %Hm1 : iprop(⌜M.lookup i = some log⌝) $$ [HM]
  · iunfold appliedLogAt at H1
    iapply ghost_map_lookup $$ HM H1
  ihave #Hlb := monoNatLbOwn_get γr.applied _ _ $$ Hauth
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, v, L, M, p
    iframe Hat Hauth HM Hp HL Hc Hkl Hfl
    ipureintro; exact HMk
  imodintro
  iexists v
  iunfold appliedAtLeast
  iframe Hlb
  ipureintro
  rcases HMk.2.1 i log Hm1 with h | ⟨-, h⟩ <;> word

open Iris.ProofMode in
/-- **An admin entry leaves the rest buckets** (`restAfter_other`: it sets no cluster field). -/
theorem srvRest_admin (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.adminKindOk rq) :
    srvRestB E γr k0 A ⊢ srvRestB E γr k0 (A ++ [m]) := by
  obtain ⟨h1, h2⟩ := adminKindOk_noCluster rq hk
  have hg : apply.dispatchKind rq ≠ .leaseGrant := fun h => by
    unfold apply.adminKindOk at hk; rw [h] at hk; exact hk
  have hr : apply.dispatchKind rq ≠ .leaseRevoke := fun h => by
    unfold apply.adminKindOk at hk; rw [h] at hk; exact hk
  iintro H
  ihave ⟨H, HU⟩ := (srvRestB_eq_at E γr A).1 $$ H
  iapply srvRestB_snoc E γr A m (appliedTable_nonLease γr A m rq ht hd hdec hg hr)
  rw [restEntry_normal _ _ rq _ ht hd hdec, apply.restAfter_other rq _ _ h1 h2
    (fun h => by unfold apply.adminKindOk at hk; rw [h] at hk; exact hk)]
  iframe H HU

/-- **After the entry, in the mode `on`** (`kvApplied_next`'s counterpart): the apply thread's KV
ghost state at the next state `x'` and auth state `st'` (the model's after `A ++ [m]`, the chain
the log's alarms give, `kvChainAt`), and the applied log the mode-`on` model of the committed raft log through `i`
(`kvLogAtM`). -/
theorem kvApplied_nextOn (γr : ReadNames) (A : List EntryModel) (m : EntryModel)
    (x' : apply.ApplyKV) (st' : auth.AuthState) (lt' : LeaseTable) (i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length + 1) (hc : x'.chain = kvChainAt γr.kv (A ++ [m]))
    (hcr : x'.crev = crevOf γr.kv (A ++ [m])) :
    kvAppliedLOn (GF := GF) γr.raft γr.kv (A ++ [m]) (st', x'.log, lt') ⊢
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x' st' (kvLeases γr.kv (A ++ [m])) ∗ kvLogAtM γr i x'.log := by
  iintro H
  ihave ⟨#HB, %Hl⟩ : iprop(srvRLogLb γr.raft (A ++ [m]) ∗
      ⌜(st', x'.log, lt') = kvFold γr.kv (A ++ [m])⌝) $$ [H]
  · iunfold kvAppliedLOn at H; icases H with ⟨#HB, -, -, %Hl⟩; iframe HB; ipureintro; exact Hl
  have hlt : kvLeases γr.kv (A ++ [m]) = lt' := by unfold kvLeases; rw [← Hl]
  rw [hlt]
  isplitl [H]
  · iunfold kvAppliedOn
    iframe H
    ipureintro; exact ⟨hc, hcr⟩
  iunfold kvLogAtM
  iexists A ++ [m]
  iframe HB
  ipureintro
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    push_cast
    omega
  · unfold kvModel
    rw [← Hl]

/-- **The certificates `apply.Apply` asks of a request that writes nothing** (a cluster request,
`kv_certPre`'s): every outcome leaves the log, which has the mode's raft witness (strict M1,
2026-11-06: `kvNxOn`, which `srvKVInvs` ties `E.Nx` to; until then `kvCert` and mvcc's
`certOk`). -/
theorem kv_certPre_keep (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (hNx : E.Nx = kvNxOn γ γk)
    (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (hp : plainCover rq)
    (hw : ¬ writeKind (apply.dispatchKind rq)) :
    kvNxOn (GF := GF) γ γk log ∗ □ E.NxT (log) ⊢ apply.certPre E c rq log := by
  iintro ⟨#Hc, #HcT⟩
  unfold apply.certPre
  imodintro
  iintro %oc %hs
  have hl : oc.logAfter log = log := by
    rcases chainStep_plain [] c rq log oc hp hs with h | ⟨h, -⟩
    · rw [h, chainLog_nonwrite rq [] log hw c]
    · exact h
  rw [hl, hNx]
  isplitl []
  · iexact Hc
  · iexact HcT

/-- `kvAppliedLOn`'s certificate and model equation. -/
theorem kvAppliedLOn_cert (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (s : OnState) :
    kvAppliedLOn (GF := GF) γ γk A s ⊢ kvAppliedLOn γ γk A s ∗ kvCert γk s.2.1 ∗
      ⌜s = kvFold γk A⌝ := by
  iintro H
  iunfold kvAppliedLOn at H
  icases H with ⟨#HB, Hhi, #Hc, %Hl⟩
  isplitl [Hhi]
  · iunfold kvAppliedLOn; iframe HB Hhi Hc; ipureintro; exact Hl
  iframe Hc
  ipureintro; exact Hl


/-- **No registration in the mode `on` either** (a conf change's id: `entryWaitOk`'s refutation of
`reqWaitR`, at `reqWaitRM`: the same claim, at the mode-off result). -/
theorem reqWaitRM_none (ρ : ReqNames) (E : apply.AEnv GF) (id : w64) :
    (□ ∀ Ψ, reqWaitR (GF := GF) ρ E id Ψ -∗ False) ⊢ □ ∀ Ψ, reqWaitRM ρ E id Ψ -∗ False := by
  iintro #H
  imodintro
  iintro %Ψ HR
  iunfold reqWaitRM at HR
  icases HR with ⟨%d, %rq, %γf, %F, Hc, Hf, %Hp⟩
  iapply H $$ %(resultΨ E ρ rq F)
  iunfold reqWaitR
  iexists d, rq, γf, F
  iframe Hc Hf
  ipureintro; exact ⟨Hp.1, rfl, Hp.2.2⟩

/-- The member's registry, from the server's view in the mode (`isServer_waitIs`'s). -/
theorem isServerM_waitIs (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢
      idWaitIs ρ.ids ρ.ids.key ρ.wait := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, #Hwi, -⟩
  iunfold waitInvM at Hwi
  icases Hwi with ⟨-, #Hn⟩
  iexact Hn

end lemmas

section row
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The apply thread's auth row with auth on, opened** (see the file header). -/
theorem srvAuthApplyResB_open (s : Loc) (E : apply.AEnv GF) (γa : auth.AuthNames)
    (st : auth.AuthState) (hM : E.authMode = .on γa) :
    srvAuthApplyResB (GF := GF) s E st ⊢ ∃ (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF)
      (hs : List auth.AuthState), ⌜E.Pk = fun _ => Pk⌝ ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      srvAuthStoreAddr s ↦□ auth.authIface stl ∗ roLendsAuthBe E.RO stl bel ∗
      -- (D67 lead 26) the write contract under the admin gate (`authApplyResB`'s)
      □ (⌜E.adminGate⌝ -∗ authWBackendAt bel (.on γa) Pk E.f (auth.authWTok T) Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD E.adminGate ∗
      auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝ ∗
      auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
      (∀ (hs' : List auth.AuthState) (st' : auth.AuthState), auth.authOwnFu γa hs' -∗
        auth.tieRes stl (.on γa) hs' -∗ ⌜hs'.getLast? = some st'⌝ -∗ auth.authWHeld γa T -∗
        auth.tpAdmin stl (.on γa) -∗ srvAuthApplyResB s E st') := by
  iintro HR
  iunfold srvAuthApplyResB at HR
  icases HR with ⟨%stl, %d, %Pk, %HtP, #Hf, HB, #Hlens, #Hro⟩
  obtain ⟨hkb, HPk⟩ := HtP
  have hB : ∀ st', authApplyResB (GF := GF) E.authMode stl st' d Pk E.f E.RD E.adminGate =
      authApplyResB (GF := GF) (.on γa) stl st' d Pk E.f E.RD E.adminGate := by intro; rw [hM]
  irevert HB
  rw [hB]
  unfold authApplyResB
  iintro ⟨%hs, %P0, %f0, %T, %be, Ho, HX, #Hw, HT, #Hlife, Hpt, Htp, %Hl, #Hwa, #Hsteps, #Hins,
    HRD⟩
  iexists stl, d.be, T, Pk, (backend.wbTok d.γB), hs
  iframe Hf Hro Hwa Hsteps Ho HX HT Htp
  isplitr
  · ipureintro; exact HPk
  isplitr
  · iintro !> Hw'
    ihave Hw' := apply.bkWTFor_tie E d hkb $$ Hw'
    iunfold apply.bkWT at Hw'
    iexact Hw'
  isplitr
  · ipureintro; exact Hl
  iintro %hs' %st' Ho' HX' %Hl' HT' Htp'
  iunfold srvAuthApplyResB
  iexists stl, d, Pk
  isplitr
  · ipureintro; exact ⟨hkb, HPk⟩
  iframe Hf Hlens Hro
  rw [hB]
  unfold authApplyResB
  iexists hs', P0, f0, T, be
  iframe Ho' HX' Hw HT' Hlife Hpt Htp' Hwa Hsteps Hins HRD
  ipureintro; exact Hl'

/-- **Publication at the apply thread's auth row** (the auth plan's E3t): with the built part's
publication (`srvUberBase`'s `authPublishM`), the row at the model's auth state `st` (the latest of
its history) gets a published index recording `st` (`authPubAt`), the row kept. -/
theorem srvAuthApplyResB_publish {Ch : apply.KChan GF} (s : Loc) (ua : GoInterface) (E : apply.AEnv GF)
    (γa : auth.AuthNames) (st : auth.AuthState) (hM : E.authMode = .on γa) :
    srvUberBase (GF := GF) s ua E Ch ⊢ srvAuthApplyResB s E st ={⊤}=∗
      srvAuthApplyResB s E st ∗ authPubAt E.authMode st := by
  iintro #Hb HR
  iunfold srvAuthApplyResB at HR
  icases HR with ⟨%stl, %d, %Pk, %HtP, #Hf, HB, #Hlens, #Hro⟩
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, -, -, -, %stl', %Hau, #HPub, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  subst Hst'
  ihave #HPub' : authPublishM (GF := GF) (.on γa) stl $$ []
  · rw [← hM]; iexact HPub
  have hB : ∀ st', authApplyResB (GF := GF) E.authMode stl st' d Pk E.f E.RD E.adminGate =
      authApplyResB (GF := GF) (.on γa) stl st' d Pk E.f E.RD E.adminGate := by intro; rw [hM]
  irevert HB
  rw [hB]
  unfold authApplyResB
  iintro ⟨%hs, %P0, %f0, %T, %be, Ho, HX, #Hw, HT, ⟨%K, #Hlife⟩, Hpt, Htp, %Hl, #Hwa, #Hsteps,
    #Hins, HRD⟩
  iunfold auth.authOwnFu at Ho
  icases Ho with ⟨Ho, Hfuel⟩
  iunfold auth.authWHeld at HT
  icases HT with ⟨Htok, Hbk⟩
  -- (the auth-on snapshot plan's Prove step) publication on the current backend
  ihave HR := (auth.authPubRes_on γa T K).2 $$ [Htok Hpt]
  · iframe Hlife Htok Hpt
  imod authPubAt_publish γa stl hs st Hl T K $$ HPub' HR Ho HX with ⟨HR, Ho, HX, #Hpa⟩
  icases (auth.authPubRes_on γa T K).1 $$ HR with ⟨-, Htok, Hpt⟩
  imodintro
  isplitl [Ho Hfuel HX Htok Hbk Hpt Htp HRD]
  · iunfold srvAuthApplyResB
    iexists stl, d, Pk
    isplitr
    · ipureintro; exact HtP
    iframe Hf Hlens Hro
    rw [hB]
    unfold authApplyResB
    iexists hs, P0, f0, T, be
    iunfold auth.authOwnFu
    iframe Ho Hfuel HX Hw Hpt Htp Hwa Hsteps Hins HRD
    isplitl [Htok Hbk]
    · iunfold auth.authWHeld; iframe Htok Hbk
    isplitr
    · iexists K; iexact Hlife
    ipureintro; exact Hl
  rw [hM]
  iexact Hpa

/-- **The apply thread publishes the auth state at its applied log** (E3u): from its KV row at the
latest auth state `sa` and the model's tie of `sa` to the committed raft log `A`, the auth state at
the log through `i` published (`appliedPubM`, what `setAppliedIndex.spec` takes with auth on). -/
theorem srvApplyKVOn_appliedPub [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    [srvSem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (hp : mvcc.api.persistent.law (GF := GF)) (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (sa : auth.AuthState) (γa : auth.AuthNames) (hM : E.authMode = .on γa) (γr : ReadNames)
    (A : List EntryModel) (i : w64) (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvKVInvs E γr ⊢ srvApplyKVOn s E γw γA lw x sa B Ch -∗
      kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ={⊤}=∗
      srvApplyKVOn s E γw γA lw x sa B Ch ∗ kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗
      appliedPubM E γr i := by
  iintro #Hk HKV Hka
  iunfold srvKVInvs at Hk
  icases Hk with ⟨-, -, -, -, #Hs, -⟩
  iunfold srvApplyKVOn at HKV
  icases HKV with ⟨%ua, Hua, #Hb, Hapf, Hakv, Hbe, Hrev, HAR, Hw⟩
  icases srvApplyKVW_cmpRight (Ch := Ch) E ua x $$ Hakv with ⟨Hcr, Hput⟩
  iunfold apply.cmpRight at Hcr
  iunfold apply.cmpRight at Hput
  imod srvApi.compactFloor_of_share hp E.kv E.γ E.Nx E.Cp E.γs (apply.cmpShare Ch.loan) x.crev
    $$ Hs Hcr with ⟨Hcr, #Hfloor⟩
  ihave Hakv := Hput $$ Hcr
  imod srvAuthApplyResB_publish s ua E γa sa hM $$ Hb HAR with ⟨HAR, #Hpa⟩
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hka, %Hch⟩
  ihave ⟨Hka, -, %Hst⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
  iunfold kvAppliedLOn at Hka
  icases Hka with ⟨#HA, Hhi, #Hkc, %Hst'⟩
  imodintro
  isplitl [Hua Hapf Hakv Hbe Hrev HAR Hw]
  · iunfold srvApplyKVOn
    iexists ua
    iframe Hua Hapf Hakv Hbe Hrev HAR
    isplitr; · iexact Hb
    iexact Hw
  isplitl [Hhi]
  · iunfold kvAppliedOn
    isplitl [Hhi]
    · iunfold kvAppliedLOn
      iframe HA Hhi Hkc
      ipureintro; exact Hst'
    ipureintro; exact Hch
  unfold appliedPubM
  iexists A
  iframe HA
  isplitr
  · ipureintro; exact hi
  isplitr
  · rw [← Hch.2]; iexact Hfloor
  rw [← kvAuth_unmasked, show kvAuth γr.kv A = sa by unfold kvAuth; rw [← Hst]]
  iexact Hpa

variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **The uber-applier's latest-state admin triples at the opened row** (see the file header). -/
theorem srv_uberAuthStepsL_at
    (hUA : apply.applierV3backend.UserAdd.fuelSpecX (GF := GF) (hG := hG))
    (hRA : apply.applierV3backend.RoleAdd.fuelSpecX (GF := GF) (hG := hG))
    (hUGR : apply.applierV3backend.UserGrantRole.fuelSpecX (GF := GF) (hG := hG))
    (hRGP : apply.applierV3backend.RoleGrantPermission.fuelSpecX (GF := GF) (hG := hG))
    (hAE : apply.applierV3backend.AuthEnable.fuelSpecX (GF := GF) (hG := hG))
    (hAD : apply.applierV3backend.AuthDisable.fuelSpecX (GF := GF) (hG := hG))
    (hUD : apply.applierV3backend.UserDelete.fuelSpecX (GF := GF) (hG := hG))
    (hUC : apply.applierV3backend.UserChangePassword.fuelSpecX (GF := GF) (hG := hG))
    (hURR : apply.applierV3backend.UserRevokeRole.fuelSpecX (GF := GF) (hG := hG))
    (hRD : apply.applierV3backend.RoleDelete.fuelSpecX (GF := GF) (hG := hG))
    (hRRP : apply.applierV3backend.RoleRevokePermission.fuelSpecX (GF := GF) (hG := hG))
    (hAu : apply.applierV3backend.Authenticate.specX (GF := GF) (hG := hG))
    (hApplyL : apply.authApplierV3.Apply.specL (GF := GF) (hG := hG))
    (hApply : apply.applierV3backend.Apply.spec (GF := GF) (hG := hG))
    (s : Loc) (ua : GoInterface) (E : apply.AEnv GF) (γa : auth.AuthNames) (stl bel : Loc)
    (T : auth.AuthBkNames) (Pk Wb : IProp GF) (hM : E.authMode = .on γa) (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberAuthStepsL ua E Ch (adminWC stl bel γa Pk E.f T Wb)
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G := by
  iintro ⟨#Hpkg, #Hb, #Hf, #Hc, #Hsteps⟩
  iunfold srvUberBase at Hb
  icases Hb with ⟨%au, %le, #Hauf, #Hlef, #Hub, -, %stl', %Hau, -, #HL, -⟩
  subst Hau
  icombine Hf Hauf gives %Hst
  have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
  subst Hst'
  have hL : authStoreLatestM (GF := GF) E.authMode (auth.authIface stl) E.RD stl =
      iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD E.authMode
        (auth.latestResC stl (.on γa) γc)) := by
    rw [hM]; rfl
  iapply (apply.uberAuthStepsL_of_base hUA hRA hUGR hRGP hAE hAD hUD hUC hURR hRD hRRP hAu hApplyL hApply ua E (auth.authIface stl)
    le (auth.tieRes stl (.on γa)) (adminWC stl bel γa Pk E.f T Wb) (auth.latestResC stl (.on γa) T) (G := G))
  iframe Hpkg Hub
  isplitr
  · ihave #HLc : iprop(□ ∀ γc : auth.AuthBkNames, apply.isAuthStoreL (auth.authIface stl) E.RD
        E.authMode (auth.latestResC stl (.on γa) γc)) $$ []
    · rw [← hL]; iexact HL
    ihave #HLT := HLc $$ %T
    iexact HLT
  rw [hM, hPk]
  iintro !> %B
  unfold adminWC
  iapply apply.isAuthStepsX_frameW
  iapply (apply.isAuthStepsX_wbMono _ _ _ _ _ _ Wb)
  iframe Hc Hsteps

variable [package_sem' : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `srvApplyKVOn`'s chain mode (`applyKV_authOn`). (Strict M1, 2026-11-06: until then with the
sole writer's certificate of its log, `srvApplyKVOn_idxCert`; the writer's facts are
`srvApplyKVOn_writer`'s.) -/
theorem srvApplyKVOn_authOn (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st B Ch ⊢ srvApplyKVOn s E γw γA lw x st B Ch ∗
      ⌜x.chain.authOn = E.authOn⌝ := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hw⟩
  ihave ⟨Hkv, %Ha⟩ := srvApplyKVW_authOn E ua x $$ Hkv
  isplitl [Hua Hkv Hw]
  · iunfold srvApplyKVOn
    iexists ua
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hb
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    iexact Hw
  ipureintro; exact Ha

/-- **The apply thread's writer facts, with auth on** (`srvApplyKV_writer`'s, at `srvKVInvs`). -/
theorem srvApplyKVOn_writer [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvKVInvs E γr ⊢ srvApplyKVOn s E γw γA lw x st B Ch ={⊤}=∗ srvApplyKVOn s E γw γA lw x st B Ch ∗
      srvApi.kvLogLb E.γs x.log ∗ E.Nx x.log ∗ ⧖ (mvcc.logCh x.log) ∗
      ⌜∃ c, MvccReachable (srvApi.stAt x.log c) ∧ x.log.length + 3 ≤ 2 ^ 63⌝ := by
  iintro #Hk H
  iunfold srvKVInvs at Hk
  icases Hk with ⟨-, -, -, -, #Hs, %Hwit, -⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := Hwit
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hrest⟩
  imod srvApplyKVW_writer Hp Hr E ⟨h1, h2, h3, h4⟩ ua x $$ Hs Hkv with ⟨Hkv, #Hlb, #Hnx, #Hrc, %Hre⟩
  imodintro
  iframe Hlb Hnx Hrc
  isplitl
  · iunfold srvApplyKVOn
    iexists ua
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hb
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    · iexact Hrest
  · ipureintro; exact Hre

/-- `srvApplyKVOn`'s backend ownership, lent (`srvApplyKV_beOwn`'s). -/
theorem srvApplyKVOn_beOwn (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st B Ch ⊢
      B ∗ (∀ B2 : IProp GF, B2 -∗ srvApplyKVOn s E γw γA lw x st B2 Ch) := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hbo, Hrest⟩
  iframe Hbo
  iintro %B2 Hbo
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  iexact Hrest

/-- **One write token, the count raised by one, with auth on** (`srvWTPool_take_n`'s). -/
theorem srvWTPool_take_nOn (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (n : Nat) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvWTTaken γp.cnt n -∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch ={⊤}=∗
      srvWT E ∗ srvWTTaken γp.cnt (n + 1) ∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch := by
  iintro #Hp Hr Hlc #Hv HKV
  icases srvApplyKVOn_beOwn s E γw x st (srvBeOwnLent s E lw) Ch $$ HKV with ⟨Hbo, HKV⟩
  icases srvBeOwnLent_frag s E $$ Hbo with ⟨%d, %Hd, Hg, Hbo⟩
  imod srvWTPool_stockOf E γp d _ $$ Hp Hlc Hg with ⟨#Hs, Hg⟩
  unfold srvWTTaken
  imod srvWTStock_take E γp d n $$ Hp Hs Hr Hv with ⟨Ht, #Hlb⟩
  ihave Hbo := Hbo $$ Hg
  ihave HKV := HKV $$ %(srvBeOwnLent s E lw) Hbo
  imodintro
  iframe HKV Hlb
  iunfold srvWT
  iexists d
  iunfold apply.bkWT
  iframe Ht
  ipureintro; exact Hd

/-- (auth-schema-fix F1) **An extra write token of the apply thread's backend**, for a receipt
and a credit, at its applier state (`srvWTPool_take_extra` over `srvApplyKVOn`; no count): an
admin step's batch transactions'. -/
theorem srvWTPool_take_extraOn (s : Loc) (E : apply.AEnv GF) (γp : WTNames) (γw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch ={⊤}=∗
      srvWT E ∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch := by
  iintro #Hp Hr Hlc HKV
  icases srvApplyKVOn_beOwn s E γw x st (srvBeOwnLent s E lw) Ch $$ HKV with ⟨Hbo, HKV⟩
  imod srvWTPool_take_extraLent s E γp $$ Hp Hr Hlc Hbo with ⟨Ht, Hbo⟩
  ihave HKV := HKV $$ %(srvBeOwnLent s E lw) Hbo
  imodintro
  iframe Ht HKV

omit raftAsm in
/-- (auth-schema-fix F1) The server's write token is the tie's backend's (`apply.bkWTFor`). -/
theorem srvWT_bkWTFor (E : apply.AEnv GF) : srvWT (GF := GF) E ⊢ apply.bkWTFor E := by
  iintro H
  iunfold srvWT at H
  icases H with ⟨%d, %Hd, Hw⟩
  iapply apply.bkWTFor_intro E d (by rw [Hd]; rfl)
  iexact Hw

/-- **The apply thread's KV log is small, with auth on** (`srvApplyKV_small`'s). -/
theorem srvApplyKVOn_small [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (hrb : receiptBound GF ≤ 2 ^ 48)
    (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (γw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvKVInvs E γr ⊢ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch ={⊤}=∗
      ⌜x.log.length ≤ mvcc.logCh x.log + 2 ∧ mvcc.logCh x.log < 2 ^ 48⌝ ∗
        srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch := by
  iintro #Hk H
  imod srvApplyKVOn_writer Hp Hr s E γr γw x st (srvBeOwnLent s E lw) Ch $$ Hk H with ⟨H, -, -, #Hrc, %Hre⟩
  ihave %Hlt := preceipt_lt _ $$ Hrc
  iframe H
  imodintro
  ipureintro
  obtain ⟨c, hre, -⟩ := Hre
  have := (srvApi.reach_len_logCh _ hre).1
  simp only [srvApi.stAt] at this
  omega

/-- The frozen hook (`applyKV_hookRO`, R8, 2026-11-07), from the apply thread's applier state in
the mode `on`. -/
theorem srvApplyKVOn_hookRO (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st (srvBeOwnLent s E lw) Ch ⊢ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch ∗ backend.plHookRO d.γB E.f := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hrest⟩
  ihave ⟨Hkv, #Hh⟩ := srvApplyKVW_hookRO E ua x d hd $$ Hkv
  iframe Hh
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  iexact Hrest

/-- **The uber-applier, the current backend's reader pool and the apply thread's reader token,
lent, with auth on** (`srvApplyKV_ua_rt_pool`'s, for `applyConfChange`). -/
theorem srvApplyKVOn_ua_rt_pool (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st ⊢ ∃ (ua : GoInterface) (d : mvcc.KBReal),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗ apply.bkRT d ∗
      backend.bkRPool d.γB d.P d.be ∗ srvBeRO d ∗
      (srvUberApplyAddr s ↦ ua -∗ apply.bkRT d -∗ backend.bkRPool d.γB d.P d.be -∗
        srvApplyKVOn s E γw γA lw x st) := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hbo, Hrest⟩
  icases srvBeOwn_pool s E $$ Hbo with ⟨%d, %Hd, #Hbro, Hpl, Hrt, Hbo⟩
  iexists ua, d
  iframe Hua Hrt Hpl Hbro
  isplitr
  · ipureintro; exact Hd
  isplitr
  · iexact Hap
  iintro Hua Hrt Hpl
  ihave Hbo := Hbo $$ Hpl Hrt
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  iexact Hrest

/-- **The uber-applier and the apply thread's reader token, lent, with auth on**
(`srvApplyKV_ua_rt`'s). -/
theorem srvApplyKVOn_ua_rt (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st ⊢ ∃ (ua : GoInterface) (d : mvcc.KBReal),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗ apply.bkRT d ∗
      (srvUberApplyAddr s ↦ ua -∗ apply.bkRT d -∗ srvApplyKVOn s E γw γA lw x st) := by
  iintro H
  icases srvApplyKVOn_ua_rt_pool s E γw x st $$ H with ⟨%ua, %d, %Hd, Hua, #Hap, Hrt, Hpl, -, Hk⟩
  iexists ua, d
  iframe Hua Hap Hrt
  isplitr
  · ipureintro; exact Hd
  iintro Hua Hrt
  iapply Hk $$ Hua Hrt Hpl

/-- **The mode-`on` row lends its part shared with the mode-off row** (`srvApplyKV_core`'s; E3p, for
`snapshot`). -/
theorem srvApplyKVOn_core (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st (srvBeOwnLent s E lw) Ch ⊢
      ∃ ua, srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch ∗
        (srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch -∗ srvApplyKVOn s E γw γA lw x st (srvBeOwnLent s E lw) Ch) := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  iexists ua
  isplitl [Hua Hkv Hbo Hra Hw]
  · iunfold srvApplyKVCore
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hbo]
    · iexact Hbo
    isplitl [Hra]
    · iexact Hra
    iexact Hw
  iintro Hc
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, -, Hkv, Hbo, Hra, Hw⟩
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  isplitl [Hra]
  · iexact Hra
  isplitl [Har]
  · iexact Har
  isplitl [Hw]
  · iexact Hw
  iexact Hrd

/-- **The mode-`on` row lends its shared part and its auth row** (`srvApplyKVOn_core`'s, with the
auth row `srvAuthApplyResB`, which lends the auth buckets to the merged snapshot's window: #7-on). -/
theorem srvApplyKVOn_coreA (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVOn (GF := GF) s E γw γA lw x st B Ch ⊢
      ∃ ua, srvApplyKVCore s E γw γA lw x ua B Ch ∗ srvAuthApplyResB s E st ∗
        (srvApplyKVCore s E γw γA lw x ua B Ch -∗ srvAuthApplyResB s E st -∗ srvApplyKVOn s E γw γA lw x st B Ch) := by
  iintro H
  iunfold srvApplyKVOn at H
  icases H with ⟨%ua, Hua, #Hb, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  iexists ua
  isplitl [Hua Hkv Hbo Hra Hw]
  · iunfold srvApplyKVCore
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hbo]
    · iexact Hbo
    isplitl [Hra]
    · iexact Hra
    iexact Hw
  isplitl [Har]
  · iexact Har
  iintro Hc Har
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, -, Hkv, Hbo, Hra, Hw⟩
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  isplitl [Hra]
  · iexact Hra
  isplitl [Har]
  · iexact Har
  isplitl [Hw]
  · iexact Hw
  iexact Hrd

/-- `srvApplyKVM`'s part shared by both modes (`srvApplyKV_core`, `srvApplyKVOn_core`). -/
theorem srvApplyKVM_core (s : Loc) (E : apply.AEnv GF) (γw : GName)
    (x : apply.ApplyKV) (st : auth.AuthState) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVM (GF := GF) s E γw γA lw x st (srvBeOwnLent s E lw) Ch ⊢
      ∃ ua, srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch ∗
        (srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch -∗ srvApplyKVM s E γw γA lw x st (srvBeOwnLent s E lw) Ch) := by
  exact srvApplyKVOn_core s E γw x st Ch

end row

end EtcdGrove
end Perennial
