/-
**A proposal's update in the auth mode `on`** (the auth plan's E2w, 2026-10-26;
`notes/decisions.md`, "E2w of the auth plan"): `kv_prop_au`'s counterpart over the mode-`on` KV
invariant (`kvInv`, E2q), which a proposer of the server in the mode `on` hands raft. The design
(decided 2026-10-26): **a client's KV update fires at the commit only if the auth state after the
committed log grants the request** (`kvGrantedL`, at the model's auth state and, auth-lease S3b,
the lease items of its log: `grantedAt`); otherwise
nothing fires, the KV state is kept (`kvModelOn_snoc_refused`), and the proposer's result says the
request was refused (`⌜¬ grantedAt …⌝`), which the apply thread's refusal answers to the client.

- `reqPropOkOn`: what a proposal of `rq` needs in the mode `on` (`reqPropOk`'s first and third
  cases: no KV write; a plain write with its client's update fired at most once, `kvOpAu1`); the
  entry is determinate at any state (`commitOkOn_plain`, the committer's obligation `commitOkOn`).
- `kv_prop_au_on`: the proposal's update from `kvInv`: the invariant extended by the entry
  (`kvInvOn_facts_snoc`, `kvWorkOn_snoc`), the client's update fired when granted
  (`kvModelOn_snoc_granted`), the state kept when refused or write-free.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthShape
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DisarmRight

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A plain request needs no admin permission (`plainCover`'s clause of each kind). -/
theorem plainReq_noAdminP (rq : apply.IRRModel) (h : plainReq rq) :
    apply.needAdminPermission rq = false := by
  obtain ⟨hc, -⟩ := h
  unfold plainCover at hc
  split at hc <;> first | exact hc.2.1 | exact hc.2 | exact hc.elim

/-- A covered request with a KV operation is of a KV kind (unit T3: a lease's grant or revocation
has a KV operation too, but is not covered). -/
theorem reqKVOp_isKV (rq : apply.IRRModel) (op : KVOp) (h : reqKVOp rq = some op)
    (hp : plainCover rq) : apply.isKVKind (apply.dispatchKind rq) = true := by
  unfold reqKVOp at h
  unfold plainCover at hp
  cases hk : apply.dispatchKind rq <;> rw [hk] at h hp <;> first | rfl | exact (hp : False).elim | (simp at h)

/-- **The committer's obligation for a plain request's entry** (`commitOkOn`): admitted (plain), and
determinate at any state (no admin permission needed). -/
theorem commitOkOn_plain (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain) (s₀ : OnState)
    (L : List EntryModel) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq) (hp : plainReq rq) :
    commitOkOn lm c₀ ch s₀ L e := by
  refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
  · rw [hed, hdec] at h; cases h
    exact Or.inl (Or.inl (Or.inl (plainReqL_of_plainReq lm rq hp)))
  · rw [hed, hdec] at h
    cases h
    intro _ ha
    rw [plainReq_noAdminP rq hp] at ha
    cases ha

/-! ### A plain request or a lease-primary claim (lease timing S5 stage B, ledger 2026-12-07): the non-write
form of `reqPropOkOn` -/

theorem plainP_noAdmin (rq : apply.IRRModel) (h : plainReq rq ∨ primaryPropOk rq ∨ alarmPropOk rq) :
    apply.needAdminPermission rq = false := by
  rcases h with h | h | h
  · exact plainReq_noAdminP rq h
  · exact h.2.1
  · exact h.2.1

theorem plainP_nonGrant (lm : lease.Mode) (rq : apply.IRRModel)
    (h : plainReq rq ∨ primaryPropOk rq ∨ alarmPropOk rq) :
    apply.dispatchKind rq ≠ .leaseGrant := by
  rcases h with h | h | h
  · exact plainReqL_nonGrant lm _ (plainReqL_of_plainReq lm _ h)
  · rw [h.1]; decide
  · rw [h.1]; decide

theorem plainP_nonCmp (rq : apply.IRRModel) (h : plainReq rq ∨ primaryPropOk rq ∨ alarmPropOk rq) :
    apply.dispatchKind rq ≠ .compaction := by
  rcases h with h | h | h
  · exact plainReq_nonCmp _ h
  · exact primaryPropOk_nonCmp _ h
  · exact alarmPropOk_nonCmp _ h

/-- **The committer's obligation for a plain request's, a lease-primary claim's or (#98) an alarm read's entry**
(`commitOkOn_plain`'s). -/
theorem commitOkOn_plainP (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain) (s₀ : OnState)
    (L : List EntryModel) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq)
    (hp : plainReq rq ∨ primaryPropOk rq ∨ alarmPropOk rq) :
    commitOkOn lm c₀ ch s₀ L e := by
  rcases hp with hp | hl
  · exact commitOkOn_plain lm c₀ ch s₀ L e d rq hed hdec hp
  refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
  · rw [hed, hdec] at h; cases h
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hl))))
  · rw [hed, hdec] at h
    cases h
    intro _ ha
    rw [plainP_noAdmin _ (Or.inr hl)] at ha
    cases ha

/-- **The committer's obligation for an alarm request's entry** (#89 step 3 P3; `commitOkOn_plainP`'s). -/
theorem commitOkOn_alarm (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain) (s₀ : OnState)
    (L : List EntryModel) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq) (hal : alarmPropOk rq) :
    commitOkOn lm c₀ ch s₀ L e := by
  refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
  · rw [hed, hdec] at h; cases h
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hal)))))
  · rw [hed, hdec] at h
    cases h
    intro _ ha
    rw [hal.2.1] at ha
    cases ha

/-- **The proposal kinds of the write form** (auth-lease S3b): a request of the auth-on log at the
lease mode (`plainReqL`), or a grant or a revocation the mode admits. -/
def writePropOk (lm : lease.Mode) (rq : apply.IRRModel) : Prop :=
  plainReqL lm rq ∨ grantPropOk lm rq ∨ revokePropOk lm rq

/-- At the lease mode `none`, the write form's kinds are the plain ones. -/
theorem writePropOk_none (rq : apply.IRRModel) : writePropOk .none rq ↔ plainReq rq := by
  unfold writePropOk
  rw [plainReqL_none]
  exact ⟨fun h => h.elim id (fun h => h.elim (fun h => absurd h (grantPropOk_false rq))
    (fun h => absurd h (revokePropOk_none rq))), Or.inl⟩

/-- A write form's request needs no admin permission. -/
theorem writePropOk_noAdmin (lm : lease.Mode) (rq : apply.IRRModel) (h : writePropOk lm rq) :
    apply.needAdminPermission rq = false := by
  rcases h with h | h | h
  · exact (plainReqL_facts lm rq h).2.1
  · exact h.2.2.1
  · exact h.2.2.1

/-- A write form's request is no compaction. -/
theorem writePropOk_nonCmp (lm : lease.Mode) (rq : apply.IRRModel) (h : writePropOk lm rq) :
    apply.dispatchKind rq ≠ .compaction := by
  rcases h with h | ⟨-, hg, -⟩ | ⟨-, hr, -⟩
  · exact plainReqL_nonCmp _ rq h
  · rw [hg]; decide
  · rw [hr]; decide

/-- A write form's request with a KV operation, other than a grant, is of a kind the auth layer
checks. -/
theorem writePropOk_authKV (rq : apply.IRRModel) (op : KVOp) (h : reqKVOp rq = some op)
    (hg : apply.dispatchKind rq ≠ .leaseGrant) : apply.authKVKind (apply.dispatchKind rq) = true := by
  unfold reqKVOp at h
  unfold apply.authKVKind
  cases hk : apply.dispatchKind rq <;> rw [hk] at h hg <;> first | rfl | exact absurd rfl hg | (simp at h)

/-- **The committer's obligation for a write form's entry** (`commitOkOn`; auth-lease S3b,
`commitOkOn_plain` at `plainEntryOn`'s three forms: a grant's and a revocation's checks are none). -/
theorem commitOkOn_L (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain) (s₀ : OnState)
    (L : List EntryModel) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq) (hp : writePropOk lm rq) :
    commitOkOn lm c₀ ch s₀ L e := by
  refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
  · rw [hed, hdec] at h; cases h
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl (Or.inl hp))
    · exact Or.inl (Or.inl (Or.inr (Or.inl hp)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp))))
  · rw [hed, hdec] at h
    cases h
    intro _ ha
    rw [writePropOk_noAdmin lm rq hp] at ha
    cases ha

/-- An admitted admin request is not a KV request. -/
theorem adminKindOk_nonKV' (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.isKVKind (apply.dispatchKind rq) = false := by
  unfold apply.adminKindOk at h
  split at h <;> simp_all [apply.isKVKind]

/-- **What an admin proposal needs in the mode `on`** (the auth plan's E3m; `KVAuthShape.lean`): an
admitted admin request (`adminKindOk`: one needing the admin permission, or (C1's A3) an
`Authenticate`, which needs none and leaves the model's state), whose `UserAdd` (if any) has a
password choice that cannot fail, from a start whose users' roles are sorted; and (E3o) with no read
field set (`noSideEffect`: `plainEntryOn`'s). (Until E3z it also excluded `RoleGrantPermission`,
determinate then only at a role with no permission; until C1's A3 it required the admin
permission, excluding `Authenticate`. For an `Authenticate` the name is wider than the request:
it needs no admin permission, and its `adminPropRes` holds trivially, the model's state kept.) -/
def adminPropOk (rq : apply.IRRModel) : Prop :=
  apply.adminKindOk rq ∧ apply.noSideEffect rq = false ∧
    (∀ m, rq.authUserAdd = some m → m.pwSure) ∧ rolesSorted srvAuthSt0

/-- **The committer's obligation for an admin entry** (`commitOkOn`): admitted, and determinate
at the state after any log (the users' roles sorted along the model, `rolesSorted_kvRaftOfOn`;
`authDet_of_sorted`). -/
theorem commitOkOn_admin (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain)
    (log₀ : mvcc.Log)
    (L : List EntryModel) (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hed : e.data = d) (hdec : apply.irrDecode d = some rq) (ha : adminPropOk rq) :
    commitOkOn lm c₀ ch (srvAuthSt0, log₀, []) L e := by
  obtain ⟨hk, hns, hpw, hsort⟩ := ha
  refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
  · rw [hed, hdec] at h; cases h; exact Or.inl (Or.inr ⟨hk, hns⟩)
  · rw [hed, hdec] at h
    cases h
    intro _ _
    apply authDet_of_sorted
    · exact rolesSorted_kvRaftOfOn c₀ ch _ L hsort
    · exact hpw

/-- **A write-free entry keeps the mode-`on` model's state** (auth state, log and table): a request
that needs no admin permission and writes nothing, let through or refused. -/
theorem kvEntryOn_nonwrite (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (e : EntryModel) (rq : apply.IRRModel) (hdec : apply.irrDecode e.data = some rq)
    (hna : apply.needAdminPermission rq = false)
    (hnw : ¬ writeKind (apply.dispatchKind rq)) :
    kvEntryOn c₀ ch s e = s := by
  have hw : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq', apply.irrDecode e.data = some rq' →
      ¬ writeKind (apply.dispatchKind rq') := by
    right; right
    intro rq' h
    rw [hdec] at h
    cases h
    exact hnw
  have hk : kvEntry c₀ ch s.2.2 s.2.1 e = s.2.1 := kvEntry_nonwrite _ _ _ _ _ hw
  have hl : kvTable c₀ ch s.2.2 e = s.2.2 := kvTable_nonwrite _ _ _ _ hw
  unfold kvEntryOn
  split
  · rw [hdec]
    simp only [hna, adminDispatchKind_of_needAdmin_false rq hna, Bool.false_eq_true,
      _root_.false_and, _root_.and_false, ↓reduceIte]
    split
    · rfl
    · rw [hk, hl]
  · rw [hk, hl]

/-- **The request is granted after the committed log `L`**: the mode-`on` model's auth state after
`L` lets it through (auth-lease S3b D2: the model's whole verdict, `kvGrantedL`, the lease check of a
leased put's or a revocation's keys at the lease items of `L`'s state included; on a request with no
lease part it is the permission check, `grantedAt_plain`). -/
def grantedAt (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) :
    Prop :=
  kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq

/-- `grantedAt` is the auth layer's verdict at the auth state after `L` (a law, so a client of
`writeGrantG` need not unfold the model; the auth-mode merge's step 5; auth-lease S3b: at the lease
items of `L`'s state). -/
theorem grantedAt_iff (γk : KVNames) (rq : apply.IRRModel)
    (L : List EntryModel) : grantedAt γk rq L ↔
      kvGrantedL (kvAuth γk L) (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq :=
  Iff.rfl

/-- A granted request passes the permission check (`kvGranted`). -/
theorem grantedAt_kvGranted {γk : KVNames} {rq : apply.IRRModel}
    {L : List EntryModel} (h : grantedAt γk rq L) : kvGranted (kvAuth γk L) rq := h.1

/-- **On a request with no lease part, `grantedAt` is the permission check** (what it was before
auth-lease S3b). -/
theorem grantedAt_plain (γk : KVNames) (rq : apply.IRRModel)
    (L : List EntryModel) (hp : plainCover rq) :
    grantedAt γk rq L ↔ kvGranted (kvAuth γk L) rq :=
  ⟨fun h => h.1, fun h => ⟨h, leaseGrantedM_of_plainCover _ _ rq hp⟩⟩

/-- **A grant is always granted** (no permission, no lease check). -/
theorem grantedAt_grant (γk : KVNames) (rq : apply.IRRModel)
    (L : List EntryModel) (hk : apply.dispatchKind rq = .leaseGrant) : grantedAt γk rq L := by
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold reqPerms at hx; rw [hk] at hx; simp at hx
  · unfold leaseGrantedM; rw [hk]; trivial

theorem admStates_nil (γk : KVNames) : admStates γk [] = [srvAuthSt0] := rfl

theorem admStates_snoc_adm (γk : KVNames) (L : List EntryModel)
    (m : EntryModel) (h : admEntry γk.c0 (kvAuth γk L) m) :
    admStates γk (L ++ [m]) = admStates γk L ++ [kvAuth γk (L ++ [m])] := by
  simp only [kvAuth_unmasked] at h ⊢; exact admStatesR_snoc_adm _ _ _ _ _ h

theorem admStates_snoc_other (γk : KVNames) (L : List EntryModel)
    (m : EntryModel) (h : ¬ admEntry γk.c0 (kvAuth γk L) m) :
    admStates γk (L ++ [m]) = admStates γk L := by
  simp only [kvAuth_unmasked] at h; exact admStatesR_snoc_other _ _ _ _ _ h

/-- The history's last state is the auth state after the log. -/
theorem admStates_last (γk : KVNames) (L : List EntryModel) :
    (admStates γk L).getLast? = some (kvAuth γk L) := by
  rw [kvAuth_unmasked]; exact admStatesR_last _ _ _ _

theorem admStates_ne_nil (γk : KVNames) (L : List EntryModel) :
    admStates γk L ≠ [] := by
  intro h; have := admStates_last γk L; rw [h] at this; cases this

theorem admStates_prefix (γk : KVNames) (L₁ L₂ : List EntryModel)
    (h : L₁ <+: L₂) : admStates γk L₁ <+: admStates γk L₂ :=
  admStatesR_prefix _ _ _ _ _ h

/-- **Logs with the same history have the same auth state.** -/
theorem srvAuthAtLog_of_admStates (γk : KVNames) (L₁ L₂ : List EntryModel)
    (h : admStates γk L₁ = admStates γk L₂) :
    kvAuth γk L₁ = kvAuth γk L₂ := by
  have h1 := admStates_last γk L₁
  rw [h, admStates_last] at h1
  exact (Option.some.inj h1).symm

/-- The history's last state, with the start's as the default. -/
theorem admStates_getLastD (γk : KVNames) (L : List EntryModel)
    (d : auth.AuthState) : (admStates γk L).getLastD d = kvAuth γk L := by
  rw [List.getLastD_eq_getLast?, admStates_last]; rfl

/-- **An entry of `rq` after `L` is recorded in the history** (the auth-mode merge's 5b): the
auth state after `L` admits its principal and its step changes the state. -/
def admRec (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) :
    Prop :=
  auth.adminOk (kvAuth γk L) (some (auth.authInfoM (apply.principalOf rq))) ∧
    adminNext rq (kvAuth γk L) ≠ kvAuth γk L

/-- An entry of a request of an admin kind is recorded exactly when `admRec`. -/
theorem admEntry_iff_admRec (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hv : uint.Z γk.c0 < uint.Z e.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) :
    admEntry γk.c0 (kvAuth γk L) e ↔ admRec γk rq L := by
  unfold admEntry admRec
  constructor
  · rintro ⟨-, -, rq', hdec', -, -, h1, h2⟩
    rw [hdec] at hdec'; cases hdec'; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨ht, hd, rq, hdec, hv, ha, h1, h2⟩

/-- **An admitted admin entry steps the auth state by the model's step.** -/
theorem srvAuthAtLog_snoc_adm (γk : KVNames) (L : List EntryModel)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) :
    kvAuth γk (L ++ [m]) = adminNext rq (kvAuth γk L) := by
  unfold kvAuth
  rw [kvFold_snoc γk L m (not_revokeSkipped_of_dec hdec (fun h => by rw [h] at ha; cases ha))
      (capEntry_of_nonwrite _ _ hdec (not_writeKind_of_admin ha)),
    kvEntryOn_admin _ _ _ m rq ht hd hdec hv ha]

end pure

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A request's lower bound for its result** (persistent; an admin request's since #101 item 6, S2, 2026-12-21,
then `adminLbRes`; a refused write's since the error reasons, 2026-12-22): the
caller's lower bound `L₀` of the requested log, as a granted write's `writeGrantG`: a prefix `Lr` of the
requested log (named `γl`) extending `L₀`, with the KV fold and the auth history of the log `L` the result
is stated at: the requested log before the entry (`Lr = L`), or raft's committed log the result is moved
to (`srvQInv`), which has the requested log's fold and history. -/
def reqLbRes (γl : GName) (γk : KVNames) (L₀ L : List EntryModel) : IProp GF :=
  iprop(∃ Lr : List EntryModel, monoListLbOwn γl Lr ∗
    ⌜L₀ <+: Lr ∧ kvFold γk Lr = kvFold γk L ∧ admStates γk Lr = admStates γk L⌝)

instance reqLbRes_persistent (γl : GName) (γk : KVNames) (L₀ L : List EntryModel) :
    Persistent (reqLbRes (GF := GF) γl γk L₀ L) := by
  unfold reqLbRes; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Logs with the same requested entries have the same history. -/
theorem admStates_eqv (γ : ServerRaftNames) (γk : KVNames)
    (A B : List EntryModel) (h : srvEqv γ A B) (hc : uint.Z γk.c0 ≤ uint.Z γ.ai0) :
    admStates γk A = admStates γk B :=
  admStatesR_eqv γ _ _ _ A B h hc


/-- **A write's result in the mode `on`** at the committed log `L` before its entry: granted (the
model's whole verdict, `grantedAt`: auth-lease S3b, a leased put's, a leased transaction's and a
revocation's lease part included; a grant always), with the client's result at the state after `L`
(left at the token `γc`, `kvRes`); or refused, (error reasons, 2026-12-22) at a prefix of the requested log
(named `γl`) above the caller's lower bound `L₀` (`reqLbRes`: a refusal after a grant the caller saw is not of a
state before it); or (#89 step 3 P3, b2) capped at the commit (`cappedAt`: `NOSPACE` raised by `L`, the request one the
capped applier refuses), nothing fired. -/
def grantedRes (γl : GName) (γk : KVNames) (rq : apply.IRRModel) (γc : GName)
    (Q : KVState → IProp GF) (L₀ L : List EntryModel) : IProp GF :=
  iprop((⌜grantedAt γk rq L ∧ ¬ cappedAt γk rq L ∧ (γk.lm = .none → kvLeases γk L = [])⌝ ∗
      kvRes γc Q (kvStateOf (kvModel γk L) (kvLeases γk L))) ∨
    (⌜¬ grantedAt γk rq L⌝ ∗ reqLbRes γl γk L₀ L) ∨
    ⌜cappedAt γk rq L⌝)

instance grantedRes_persistent (γl : GName) (γk : KVNames) (rq : apply.IRRModel)
    (γc : GName) (Q : KVState → IProp GF) (L₀ L : List EntryModel) :
    Persistent (grantedRes (GF := GF) γl γk rq γc Q L₀ L) := by
  unfold grantedRes; infer_instance

/-- **A grant's commit output, unless capped** (#89 piece E): `grantOutK` at the committed log `L` before the entry, or the
request was capped there (`cappedAt`): a grant the capped applier refuses commits no stamp and no promise. -/
def grantOutCap (γk : KVNames) (rq : apply.IRRModel) (τ0 : Rat) (γg : GName) (L : List EntryModel) : IProp GF :=
  iprop(⌜cappedAt γk rq L⌝ ∨ grantOutK γk rq τ0 γg L)

instance grantOutCap_persistent (γk : KVNames) (rq : apply.IRRModel) (τ0 : Rat) (γg : GName)
    (L : List EntryModel) : Persistent (grantOutCap (GF := GF) γk rq τ0 γg L) := by
  unfold grantOutCap; infer_instance

/-- **An admin proposal's result in the mode `on`** at the committed log `L` before its entry: the
users' roles sorted there and the entry determinate, so the auth state after it is the model's step
`adminNext rq` of the state after `L` (the auth plan's E3m). -/
def adminPropRes (γk : KVNames) (rq : apply.IRRModel) (L : List EntryModel) :
    IProp GF :=
  iprop(⌜rolesSorted (kvFold γk L).1 ∧ authDet rq (kvFold γk L).1⌝)

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A write's grant, as the server tells its client's update at the commit** (persistent; the
auth-mode merge's step 5, 2026-10-29): for some header `hm` the server stamped on the request
`rq₀`, one the caller's binding admits (`Gb hm`: with the server's, `hdrBoundM true`), the
committed prefix `L` of the server's requested log before the write's entry extends the caller's
lower bound `L₀` (`srvReqLogLb`), the model grants the stamped request there (`grantedAt`), and
`L`'s KV state is the one the update linearizes at; (5b) and a lower bound of the auth history
along `L` (`authHistLb`); (C2, #84 part 2, 2026-12-07: coordinator-E #84 7473763835, option (i)) and a
lower bound of the requested log `γk.rlog` at `L` (`monoListLbOwn`), from the requested log's authority at
the commit (the granted arm of the apply), so that a caller can state a write's check at one prefix
(`writeCheckedD`). (Auth-lease S4, the thaw of 2026-11-18, approved by the user: option
(A)) At a revocable-mode grant of the id `g` (`rqRevGrantId`), `g` is fresh in `σ`'s history: no key
had the lease `g` at any revision up to `σ`'s (the log's grant ids are distinct, `kvGrantIds`, and
every lease ever attached is a grant id of the log, `kvStateOf_grant_fresh`). It rests on what makes
the grant ids distinct: in the revocable mode every grant request carries `ID = 0`, so the server
draws its id (`EtcdServer.LeaseGrant.spec`'s premise; clientv3 always sends `0`, a raw gRPC client
need not), the members' generator prefixes are distinct after the 63-bit mask (`kvPfxOk`,
`issues/etcd-lease-id-mask-member-prefix.md`), and no two generators issue the same id (the
`IdIssue` extension's trusted semantics; `nonissues/etcd-request-id-restart-reuse.md`). It says
nothing of the table (`kvOpStep`'s `leaseGrantOk` checks the current one).
The margin: stated in the server's model of the log (`grantedAt`), not in a client's vocabulary
(`grantedAt_iff`). -/
def writeGrantG (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) : IProp GF :=
  iprop(∃ (hm : apply.HeaderModel) (L : List EntryModel), Gb hm ∗
    authHistLb γk (admStates γk L) ∗ monoListLbOwn γk.rlog L ∗
    ⌜L₀ <+: L ∧ grantedAt γk (apply.withHeader rq₀ hm) L ∧
      kvStateOf (kvModel γk L) (kvLeases γk L) = σ ∧
      ∀ g, rqRevGrantId γk.lm rq₀ = some g →
        ∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ g⌝)

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- A grant at a binding `Gb'` that gives `Gb` is one at `Gb` (the contexts a server derives from
a request's bind the same headers, `hdrBoundM_ctx`). -/
theorem writeGrantG_mono (γk : KVNames) (Gb Gb' : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) (h : ∀ hm, Gb' hm ⊢ Gb hm) :
    writeGrantG γk Gb' rq₀ L₀ σ ⊢ writeGrantG γk Gb rq₀ L₀ σ := by
  unfold writeGrantG
  iintro ⟨%hm, %L, Hb, #Hh, #Hr, %Hp⟩
  iexists hm, L
  isplitl
  · iapply h $$ Hb
  iframe Hh Hr
  ipureintro; exact Hp

/-- A grant past a lower bound `L₁` of the requested log is one past each of its prefixes `L₀`. -/
theorem writeGrantG_lb (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ L₁ : List EntryModel) (σ : KVState) (h : L₀ <+: L₁) :
    writeGrantG γk Gb rq₀ L₁ σ ⊢ writeGrantG γk Gb rq₀ L₀ σ := by
  unfold writeGrantG
  iintro ⟨%hm, %L, Hb, #Hh, #Hr, %Hp⟩
  iexists hm, L
  iframe Hb Hh Hr
  ipureintro; exact ⟨h.trans Hp.1, Hp.2⟩

open Iris.ProofMode in
/-- `writeGrantG_mono` under a persistent hypothesis `P` (O2's monotonicity laws, 2026-11-23). -/
theorem writeGrantG_mono_with (γk : KVNames) (Gb Gb' : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) (P : IProp GF) [Persistent P]
    (h : ∀ hm, P ∗ Gb' hm ⊢ Gb hm) :
    P ∗ writeGrantG γk Gb' rq₀ L₀ σ ⊢ writeGrantG γk Gb rq₀ L₀ σ := by
  unfold writeGrantG
  iintro ⟨#HP, %hm, %L, Hb, #Hh, #Hr, %Hp⟩
  iexists hm, L
  isplitl [Hb]
  · iapply h $$ [Hb]
    iframe HP Hb
  iframe Hh Hr
  ipureintro; exact Hp

/-- **A write's grant in the client's terms** (auth-lease S3b): the stamped request is granted by
the auth state after `L`, the lease part at the lease items of the state `σ` the update fires at. -/
theorem writeGrantG_granted (γk : KVNames) (Gb : apply.HeaderModel → IProp GF)
    (rq₀ : apply.IRRModel) (L₀ : List EntryModel) (σ : KVState) :
    writeGrantG γk Gb rq₀ L₀ σ ⊢ ∃ (hm : apply.HeaderModel) (L : List EntryModel), Gb hm ∗
      authHistLb γk (admStates γk L) ∗
      ⌜L₀ <+: L ∧ kvGrantedL (kvAuth γk L) (mvcc.leaseItemsOf σ.kvs) (apply.withHeader rq₀ hm)⌝ := by
  unfold writeGrantG
  iintro ⟨%hm, %L, Hb, #Hh, -, %Hp⟩
  iexists hm, L
  iframe Hb Hh
  ipureintro
  obtain ⟨h1, h2, h3, -⟩ := Hp
  refine ⟨h1, ?_⟩
  rw [← h3, kvStateOf_kvs]
  exact h2

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **A grant's conversion** (persistent; #92 7729915068/7730059901, ledger 2026-12-15 `grantConv`): every
header bound as `Gb` says is, after an update at `⊤`, bound as `G` says. A write permit at the caller's binding
`Gb` carries some `G` with it, the binding its client's update is told: the proposal (`kv_prop_au_M`, at `⊤`)
converts the stamped header's `Gb hm` to `G hm` before the update's commit, which runs at `∅` and can open no
invariant. `G := Gb` is the identity (`grantConv_refl`); an auth-on bridge takes the view's binding, converted
from the member's token binding by the token registry's update (`R1Upd`). -/
def grantConv (Gb G : apply.HeaderModel → IProp GF) : IProp GF :=
  iprop(□ ∀ hm : apply.HeaderModel, □ Gb hm ={⊤}=∗ □ G hm)

instance grantConv_persistent (Gb G : apply.HeaderModel → IProp GF) :
    Persistent (grantConv (GF := GF) Gb G) := by
  unfold grantConv; infer_instance

/-- **A client's update of the auth history by the admin request `rq₀`** (persistent; the
auth-mode merge's 5b): fired at the commit of each entry of `rq₀` the model records in the history
(`admEntry`), from the view `hs` (`authHistView`) to the view after the entry. It is told the
header `hm` the server stamped (one the caller's binding admits, `Gb hm`), the logs `L` before the
entry and `L ++ [e]` after it, the entry's admission at `hs`'s last state (`auth.adminOk`) and its
step's determinacy there (`authDet`), and the history after it; `□ Q hs`. -/
def histAu (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(□ AU <{ ∃∃ (hs : List auth.AuthState), authHistView γk hs }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (e : EntryModel),
         Gb hm ∗ srvReqLogLb γ L ∗ srvReqLogLb γ (L ++ [e]) ∗
         ⌜apply.irrDecode e.data = some (apply.withHeader rq₀ hm) ∧ admStates γk L = hs ∧
          auth.adminOk (hs.getLastD srvAuthSt0)
            (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
          authDet (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0) ∧
          admStates γk (L ++ [e]) =
            hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]⌝ ∗
         authHistView γk (hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]),
       COMM □ Q hs }>)

instance histAu_persistent (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : Persistent (histAu (GF := GF) γ γk Gb rq₀ Q) := by
  unfold histAu; infer_instance

/-- **A client's update of the auth history by the admin request `rq₀`, fired at most once**
(#101 item 6, option 2, 2026-12-21): `histAu`'s atomic update without the outer `□`, an ordinary
resource that the one proposal carrying it spends at its entry's commit (`srvPropAu1`, fired at most
once). Its result `□ Q hs` is persistent, as `histAu`'s. A persistent `histAu` is one
(`histAu1_of_histAu`); a client offers this one, which a refusal gives back. -/
def histAu1 (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) : IProp GF :=
  iprop(AU <{ ∃∃ (hs : List auth.AuthState), authHistView γk hs }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
    <{ ∃ (hm : apply.HeaderModel) (L : List EntryModel) (e : EntryModel),
         Gb hm ∗ srvReqLogLb γ L ∗ srvReqLogLb γ (L ++ [e]) ∗
         ⌜apply.irrDecode e.data = some (apply.withHeader rq₀ hm) ∧ admStates γk L = hs ∧
          auth.adminOk (hs.getLastD srvAuthSt0)
            (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
          authDet (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0) ∧
          admStates γk (L ++ [e]) =
            hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]⌝ ∗
         authHistView γk (hs ++ [adminNext (apply.withHeader rq₀ hm) (hs.getLastD srvAuthSt0)]),
       COMM □ Q hs }>)

/-- A persistent update of the history is one fired at most once. -/
theorem histAu1_of_histAu (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) :
    histAu (GF := GF) γ γk Gb rq₀ Q ⊢ histAu1 γ γk Gb rq₀ Q := by
  unfold histAu histAu1
  exact intuitionistically_elim

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]


/-- The identity conversion. -/
theorem grantConv_refl (Gb : apply.HeaderModel → IProp GF) : ⊢ grantConv (GF := GF) Gb Gb := by
  unfold grantConv
  iintro !> %hm #H
  imodintro; iexact H

/-- Conversions compose. -/
theorem grantConv_trans (G1 G2 G3 : apply.HeaderModel → IProp GF) :
    grantConv (GF := GF) G1 G2 ∗ grantConv G2 G3 ⊢ grantConv G1 G3 := by
  unfold grantConv
  iintro ⟨#H12, #H23⟩ !> %hm #H
  imod H12 $$ %hm H with #H2
  iapply H23 $$ %hm H2

/-- An entailment is a conversion. -/
theorem grantConv_of_mono (Gb G : apply.HeaderModel → IProp GF) (h : ∀ hm, Gb hm ⊢ G hm) :
    ⊢ grantConv (GF := GF) Gb G := by
  unfold grantConv
  iintro !> %hm #H
  imodintro
  iintro !>
  iapply h $$ H

/-- An entailment under a persistent `P` is a conversion. -/
theorem grantConv_of_mono_with (Gb G : apply.HeaderModel → IProp GF) (P : IProp GF) [Persistent P]
    (h : ∀ hm, P ∗ Gb hm ⊢ G hm) :
    P ⊢ grantConv (GF := GF) Gb G := by
  unfold grantConv
  iintro #HP !> %hm #H
  imodintro
  iintro !>
  iapply h $$ [HP H]
  iframe HP H

/-- A conversion before an entailment. -/
theorem grantConv_pre (G0 Gb G : apply.HeaderModel → IProp GF) (h : ∀ hm, G0 hm ⊢ Gb hm) :
    grantConv (GF := GF) Gb G ⊢ grantConv G0 G := by
  iintro #H
  iapply grantConv_trans G0 Gb G
  iframe H
  iapply grantConv_of_mono G0 Gb h

/-- A conversion before an entailment under a persistent `P`. -/
theorem grantConv_pre_with (G0 Gb G : apply.HeaderModel → IProp GF) (P : IProp GF) [Persistent P]
    (h : ∀ hm, P ∗ G0 hm ⊢ Gb hm) :
    P ∗ grantConv (GF := GF) Gb G ⊢ grantConv G0 G := by
  iintro ⟨#HP, #H⟩
  iapply grantConv_trans G0 Gb G
  iframe H
  iapply grantConv_of_mono_with G0 Gb P h $$ HP

/-- Apply a conversion. -/
theorem grantConv_apply (Gb G : apply.HeaderModel → IProp GF) (hm : apply.HeaderModel) :
    grantConv (GF := GF) Gb G ∗ □ Gb hm ⊢ |={⊤}=> □ G hm := by
  unfold grantConv
  iintro ⟨#H, #Hb⟩
  iapply H $$ %hm Hb

/-- An update told a weaker header bound (`Gb ⊢ Gb'`) is one told the stronger. -/
theorem histAu_mono (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (h : ∀ hm, Gb hm ⊢ Gb' hm) :
    histAu (GF := GF) γ γk Gb' rq₀ Q ⊢ histAu γ γk Gb rq₀ Q := by
  unfold histAu
  refine intuitionistically_mono (aupd_post_mono (fun x y => ?_))
  rcases x with ⟨hs, ⟨⟩⟩
  simp only [Std.Tele.app, ULift.down]
  iintro ⟨%hm, %L, %e, Hb, Hr⟩
  iexists hm, L, e
  iframe Hr
  iapply h $$ Hb

open Iris.ProofMode in
/-- `histAu_mono` under a persistent hypothesis `P` (O2's monotonicity laws, 2026-11-23). -/
theorem histAu_mono_with (γ : ServerRaftNames) (γk : KVNames)
    (Gb Gb' : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (P : IProp GF) [Persistent P] (h : ∀ hm, P ∗ Gb hm ⊢ Gb' hm) :
    P ∗ histAu (GF := GF) γ γk Gb' rq₀ Q ⊢ histAu γ γk Gb rq₀ Q := by
  unfold histAu
  iintro ⟨#HP, #H⟩
  imodintro
  iapply aupd_post_mono_with P
  rotate_left
  · iframe HP H
  intro x y
  rcases x with ⟨hs, ⟨⟩⟩
  simp only [Std.Tele.app]
  iintro ⟨#HP, %hm, %L, %e, Hb, Hr⟩
  iexists hm, L, e
  iframe Hr
  iapply h $$ [Hb]
  iframe HP Hb

end defs

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **An admin request's result for its client's history update** at the log `L` before its
entry (persistent; 5b): a lower bound of the history along `L` (`authHistLb`: what ties a reply's
state to its client's view), and recorded (`admRec`) with the update's result at the history along
`L`, or not recorded (the auth state kept). -/
def adminRecRes (γk : KVNames) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L : List EntryModel) : IProp GF :=
  iprop(authHistLb γk (admStates γk L) ∗
    ((⌜admRec γk rq L⌝ ∗ □ Q (admStates γk L)) ∨ ⌜¬ admRec γk rq L⌝))

instance adminRecRes_persistent (γk : KVNames) (rq : apply.IRRModel)
    (Q : List auth.AuthState → IProp GF) (L : List EntryModel) :
    Persistent (adminRecRes (GF := GF) γk rq Q L) := by
  unfold adminRecRes; infer_instance

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The unspent update of an admin request not recorded** (persistent; at most once on the default client, #101
item 6, 2026-12-22): at the log `L` before its entry, the request was recorded (`admRec`, its update fired), or the
permission `U` it was proposed with is left for the token `γu`'s holder, the proposer (`kvRes`'s pattern): an entry
the auth store refuses keeps the auth state on every member, so the caller may use its update again. -/
def adminRefundRes (γk : KVNames) (rq : apply.IRRModel) (γu : GName) (U : IProp GF)
    (L : List EntryModel) : IProp GF :=
  iprop(⌜admRec γk rq L⌝ ∨ inv kvResN iprop(U ∨ kvResTok γu))

instance adminRefundRes_persistent (γk : KVNames) (rq : apply.IRRModel) (γu : GName) (U : IProp GF)
    (L : List EntryModel) : Persistent (adminRefundRes (GF := GF) γk rq γu U L) := by
  unfold adminRefundRes; infer_instance


/-- **What a proposal of `rq₀` stamped with the header `hm` needs in the mode `on`**
(`reqPropOk`'s, see the header): a plain request with no KV write (`Qr` trivial); or a request of
the KV operation `op` with its client's update fired at most once, `Qr` its result if granted
(`grantedRes`), the update told its grant when it fires (`writeGrantG`, at the client's lower bound
`L₀` of the requested log; the auth-mode merge's step 5): a plain request or (auth-lease S3b, at the
revocable lease mode) a leased put or transaction, a grant (with its id's claim right, `grantIdOwn`)
or a revocation (`writePropOk`), every one carrying its client's update. Or (E3m) an admin request meeting `adminPropOk`, `Qr` its
step's determinacy at the commit (`adminPropRes`): one needing no admin permission (C1's
`Authenticate`) with nothing else; one needing it (5b) with its client's update of the auth
history (`histAu1`, fired at most once: #101 item 6, 2026-12-21; until then the persistent `histAu`), `Qr` also its
result if recorded (`adminRecRes`) and (#101 item 6, S2) a prefix of the requested log above the caller's lower
bound `L₀` with the fold and history it was applied at (`reqLbRes`), as a write's `writeGrantG`; the update is given
as a permission `U` it follows from, which `Qr` gives back if the entry is not recorded (`adminRefundRes`, 2026-12-22). Or (the `cmp` removal's Stage B,
2026-12-06; until then no compaction in the mode `on`) a compaction, `reqPropOk`'s form at the
stamped request: in M2's scope, at a reached revision at least the cluster's retention behind a
reached one (`kvRevLbZ`), its result trivial. (Lease timing S5 stage B, ledger 2026-12-07:) The non-write
form admits a lease-primary claim too (`primaryPropOk`), and (#89 piece F, 2026-12-24) an alarm request the server admits
(`alarmPropOk`: the apply thread's `ACTIVATE` of `NOSPACE`, `server.go:2058-2063`), which until then only `reqPropOk` did; (#102 item 16) a `DEACTIVATE` once the right to
disarm is spent (`disarmPropOk`). (Claim tie step 1, ledger 2026-12-07:) The write form's
request carries no lease-primary claim (`leaseRevokeClaim = 0`: a client's; only `revokeExpiredLease` sets one,
with no client's update), so no later claim supersedes the client's update. Or (#102 item 5, 2026-12-22) an auth query,
with no update, `Qr` a prefix of the requested log above the caller's lower bound `L₀` with the fold and history the
query was answered at (`reqLbRes`): its answer is the result's (`apply.authQueryAr`), at that fold's auth state. -/
def reqPropOkOn (γ : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (hm : apply.HeaderModel)
    (Qr : List EntryModel → IProp GF) : IProp GF :=
  iprop((⌜(plainReq (apply.withHeader rq₀ hm) ∨ primaryPropOk (apply.withHeader rq₀ hm) ∨
      alarmPropOk (apply.withHeader rq₀ hm)) ∧ ¬ writeKind (apply.dispatchKind (apply.withHeader rq₀ hm)) ∧
      rqShape .none (apply.withHeader rq₀ hm) ∧
      Qr = fun _ => iprop(True)⌝ ∗ disarmPropOk γk (apply.withHeader rq₀ hm)) ∨
    (∃ (op : KVOp) (Q : KVState → IProp GF) (γc γg : GName) (τ0 : Rat) (L₀ : List EntryModel),
      ⌜(plainReqL γk.lm (apply.withHeader rq₀ hm) ∨ grantPropOk γk.lm (apply.withHeader rq₀ hm) ∨
          revokePropOk γk.lm (apply.withHeader rq₀ hm)) ∧ reqKVOp (apply.withHeader rq₀ hm) = some op ∧
        rqShape γk.lm (apply.withHeader rq₀ hm) ∧
        Qr = (fun L => iprop(grantedRes γ.raft.log γk (apply.withHeader rq₀ hm) γc Q L₀ L ∗
          grantOutCap γk (apply.withHeader rq₀ hm) τ0 γg L)) ∧
        (apply.withHeader rq₀ hm).leaseRevokeClaim = W64 0⌝ ∗
      (⌜rqRevGrantId γk.lm (apply.withHeader rq₀ hm) ≠ none⌝ → realTimeLbK γk τ0) ∗ srvReqLogLb γ L₀ ∗ kvAu1G γk (kvOpStep op) (writeGrantG γk Gb rq₀ L₀) Q ∗
      grantIdOwn γk (apply.withHeader rq₀ hm)) ∨
    ⌜adminPropOk (apply.withHeader rq₀ hm) ∧
      apply.needAdminPermission (apply.withHeader rq₀ hm) = false ∧
      Qr = adminPropRes γk (apply.withHeader rq₀ hm)⌝ ∨
    (∃ (Q : List auth.AuthState → IProp GF) (L₀ : List EntryModel) (γu : GName) (U : IProp GF),
      ⌜adminPropOk (apply.withHeader rq₀ hm) ∧
        apply.needAdminPermission (apply.withHeader rq₀ hm) = true ∧
        Qr = fun L => iprop(((adminPropRes γk (apply.withHeader rq₀ hm) L ∗
          adminRecRes γk (apply.withHeader rq₀ hm) Q L) ∗ reqLbRes γ.raft.log γk L₀ L) ∗
          adminRefundRes γk (apply.withHeader rq₀ hm) γu U L)⌝ ∗
      srvReqLogLb γ L₀ ∗ U ∗ □ (U -∗ histAu1 γ γk Gb rq₀ Q)) ∨
    (⌜compactPropOk (apply.withHeader rq₀ hm) ∧ rqShape γk.lm (apply.withHeader rq₀ hm) ∧
        Qr = fun _ => iprop(True)⌝ ∗
      ∃ r : w64, ⌜(apply.withHeader rq₀ hm).compaction = some r⌝ ∗ kvRevLbZ γk (sint.Z r + γk.cret)) ∨
    (∃ L₀ : List EntryModel,
      ⌜apply.authQueryOk (apply.withHeader rq₀ hm) ∧ Qr = reqLbRes γ.raft.log γk L₀⌝ ∗ srvReqLogLb γ L₀))

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem kvModelOn_snoc_nonwrite (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (hdec : apply.irrDecode e.data = some rq)
    (hna : apply.needAdminPermission rq = false)
    (hnw : ¬ writeKind (apply.dispatchKind rq)) :
    kvModel γk (L ++ [e]) = kvModel γk L := by
  rw [kvModelOn_snoc γk L e (not_revokeSkipped_of_nonwrite (Or.inr (Or.inr fun rq' h' => by
    rw [hdec] at h'; cases h'; exact hnw))) (capEntry_of_nonwrite _ _ hdec hnw), kvEntryOn_nonwrite _ _ _ e rq hdec hna hnw]
  rfl

theorem kvLeasesOn_snoc_nonwrite (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (hdec : apply.irrDecode e.data = some rq)
    (hna : apply.needAdminPermission rq = false)
    (hnw : ¬ writeKind (apply.dispatchKind rq)) :
    kvLeases γk (L ++ [e]) = kvLeases γk L := by
  rw [kvLeasesOn_snoc γk L e (not_revokeSkipped_of_nonwrite (Or.inr (Or.inr fun rq' h' => by
    rw [hdec] at h'; cases h'; exact hnw))) (capEntry_of_nonwrite _ _ hdec hnw), kvEntryOn_nonwrite _ _ _ e rq hdec hna hnw]
  rfl

/-- **The mode-`on` workload facts, one entry on** (`kvWork_snoc`'s). -/
theorem kvWorkOn_snoc (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : entryShapeOn γk.lm e) (hc : e.typ ≠ W32 0 → ccPolOk cfg e.data) (hk : entryPutsOk e)
    (ha : attrEntryOk cfg.cfg e) (hw : γk.au = true ∨ ∀ w, entryInW w e) :
    ⊢ kvWork (GF := GF) cfg γk L -∗ entryClaim γk.ids e -∗ entryLead cfg.cl e -∗
      kvWork cfg γk (L ++ [e]) := by
  iintro Hw #He #Hel
  iunfold kvWork at Hw
  icases Hw with ⟨%Hsh, ⟨#Hcl, #Hls⟩, %wl, #Hpin, %Hwl⟩
  iunfold kvWork
  isplitr
  · ipureintro
    obtain ⟨hs0, hc0, hk0, hl0, ha0⟩ := Hsh
    refine ⟨fun m hm => ?_, fun m hm => ?_, logPutsOk_snoc L e hk0 hk, hl0,
      (attrLogOk_append _ _ _).2 ⟨ha0, fun m hm => by rw [List.mem_singleton] at hm; subst hm; exact ha⟩⟩
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hs0 m hm
      · subst hm; exact hs
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hc0 m hm
      · subst hm; exact hc
  isplitr
  · isplitr
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hcl He
    · iapply BigSepL.bigSepL_snoc.2
      iframe Hls Hel
  iexists wl
  iframe Hpin
  ipureintro
  refine ⟨kvWlOk_snoc Hwl.1 (fun w hw' => ?_), Hwl.2⟩
  rcases hw with hau | hall
  · rw [Hwl.2 hau] at hw'; cases hw'
  · exact hall w

/-- **A compaction proposal's update in the mode `on`** (N3 3a-ii; `kv_prop_au_cmp`'s, over `kvInv`):
`reqPropOkOn`'s compaction form (in M2's scope, of a good shape, at a reached revision `r`), for data
claimed under the request's id. The entry leaves the model, the lease table and the auth history (a
compaction is no write and needs no admin permission: `kvModelOn_snoc_nonwrite`,
`admStates_snoc_noadmin`), is admitted (`plainEntryOn`'s compaction disjunct), and its claim
(`cmpEntryOk`) is the proposer's bound, placed below the committed log through `kvInv`'s tie
`γk.rlog = γ.raft.log`. The result is `True`. -/
theorem kv_prop_au_cmp_on (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E)
    (r : w64) (hr : rq.compaction = some r)
    (hform : compactPropOk rq ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      kvRevLbZ γk (sint.Z r + γk.cret) ={E}=∗ srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hcl #Hreg #Hr
  iunfold kvRevLbZ at Hr
  icases Hr with ⟨%L₀, #HL0, %HL0r⟩
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  -- the revision's bound, on the cluster's requested log (the invariant's tie), below the log
  have hrl : γk.rlog = γ.raft.log := Hok.2.2.2.2.2.2.1
  ihave #HL0' : srvReqLogLb γ L₀ $$ []
  · unfold srvReqLogLb; rw [← hrl]; iexact HL0
  ihave ⟨HL, %Hpre⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL0']
  · iframe HL HL0'
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hdec' : apply.irrDecode e.data = some rq := by rw [hed]; exact hdec
    have hent : kvModel γk (L ++ [e]) = kvModel γk L :=
      kvModelOn_snoc_nonwrite γk L e rq hdec' hform.1.2.2 (compactPropOk_nonwrite rq hform.1)
    have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L :=
      kvLeasesOn_snoc_nonwrite γk L e rq hdec' hform.1.2.2 (compactPropOk_nonwrite rq hform.1)
    -- the committer's obligation: admitted (the compaction disjunct), determinate (no admin permission)
    have hc : commitOkOn γk.lm γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L e := by
      refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
      · rw [hdec'] at h; cases h; exact Or.inr (Or.inl hform.1)
      · rw [hdec'] at h; cases h
        intro _ hna; rw [hform.1.2.2] at hna; cases hna
    -- the entry's claim: its revision one of the model's before it
    have hclaim : cmpEntryOk γk L e := by
      intro _ _ rq' h _
      rw [hdec'] at h
      cases h
      refine ⟨hform.1, fun r' hr' => ?_⟩
      rw [hr] at hr'
      cases hr'
      have h1 := HL0r
      have h2 := (kvModel_prefix γk L₀ L Hpre).length_le
      omega
    have hsh : entryShapeOn γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, hdec', ⟨id, hid⟩, Or.inl hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq (by rw [hform.1.1.1]; decide)
    ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
      (Or.inr fun w => entryInW_of_data w e d rq hed hdec (fun op hop => by
        unfold reqKVOp at hop; rw [hform.1.1.1] at hop; cases hop)) $$ Hw Hecl
      HentryLead
    ihave HG := kvGrantDepM_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hdec'] at h'; cases h'; rw [hform.1.1.1]; decide))
      (by unfold kvModelSt; rw [hent, hentL]) $$ HG
    imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (by rw [hform.1.1.1]; decide))) $$ Heo with Heo
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext
      iexists L ++ [e]
      rw [hent, hentL, admStates_snoc_noadmin γk L e rq hdec' hform.1.2.2]
      iframe HL Hσ Hh Hw' HG Heo
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx' hc hclaim (by omega)
        (fun _ rq' h' => by rw [hdec'] at h'; cases h'; rw [hform.1.1.1]; decide)
    imodintro
    iintro !>
    itrivial

/-- **An auth query's entry keeps the whole model's state** (#102 item 5): refused or answered. -/
theorem kvEntryOn_query (c₀ : w64) (ch : apply.Chain) (s : OnState) (e : EntryModel) (rq : apply.IRRModel)
    (hdec : apply.irrDecode e.data = some rq) (hq : apply.authQueryOk rq) : kvEntryOn c₀ ch s e = s := by
  have hoth := authQueryOk_other rq hq
  have hw : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq', apply.irrDecode e.data = some rq' →
      ¬ writeKind (apply.dispatchKind rq') := by
    right; right
    intro rq' h
    rw [hdec] at h; cases h
    exact hoth.1
  have hk : kvEntry c₀ ch s.2.2 s.2.1 e = s.2.1 := kvEntry_nonwrite _ _ _ _ _ hw
  have hl : kvTable c₀ ch s.2.2 e = s.2.2 := kvTable_nonwrite _ _ _ _ hw
  unfold kvEntryOn
  split
  · rw [hdec]
    simp only [authQueryOk_next rq hq, hoth.2.2.2.2.2, Bool.false_eq_true, _root_.false_and, ↓reduceIte, hk, hl]
    split <;> first | rfl | (split <;> rfl)
  · rw [hk, hl]

theorem kvFold_snoc_query (γk : KVNames) (L : List EntryModel) (e : EntryModel) (rq : apply.IRRModel)
    (hdec : apply.irrDecode e.data = some rq) (hq : apply.authQueryOk rq) :
    kvFold γk (L ++ [e]) = kvFold γk L := by
  rw [kvFold_snoc γk L e (not_revokeSkipped_of_dec hdec (authQueryOk_other rq hq).2.2.2.1)
      (capEntry_of_nonwrite _ _ hdec (authQueryOk_other rq hq).1), kvEntryOn_query _ _ _ e rq hdec hq]

/-- **An auth query's update in the mode `on`** (#102 item 5; `reqPropOkOn`'s last form, as `kv_prop_au_cmp_on`):
the entry keeps the KV state, the lease table, the auth state and the history; its result is the prefix of the
requested log before it, above the caller's `L₀`. -/
theorem kv_prop_au_query_on (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : reqDataOk d rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hau : γk.au = true) (L₀ : List EntryModel) (hq : apply.authQueryOk rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗
      srvReqLogLb γ L₀ ={E}=∗ srvPropAu1 γ d (reqLbRes γ.raft.log γk L₀) := by
  have Hdisj := kvN_raftN
  have hoth := authQueryOk_other rq hq
  iintro #Hinv #Hcl #Hreg #HL0'
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  have HkvM' := kvMainN_sub_of kvN_raftN
  iinv Hinv with >Hi Hclose
  all_goals try exact HkvM'
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  ihave ⟨HL, %Hpre⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL0']
  · iframe HL HL0'
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
    have hdec' : apply.irrDecode e.data = some rq := by rw [hed]; exact hdec
    have hf : kvFold γk (L ++ [e]) = kvFold γk L := kvFold_snoc_query γk L e rq hdec' hq
    have hent : kvModel γk (L ++ [e]) = kvModel γk L := congrArg (fun x => x.2.1) hf
    have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L := congrArg (fun x => x.2.2) hf
    have hadm : admStates γk (L ++ [e]) = admStates γk L := by
      apply admStates_snoc_other
      rintro ⟨-, -, rq', hd', -, -, -, hne⟩
      rw [hdec'] at hd'; cases hd'
      exact hne (authQueryOk_next rq hq _)
    -- the committer's obligation: admitted (the query disjunct), determinate
    have hc : commitOkOn γk.lm γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L e := by
      refine ⟨fun _ _ rq' h => ?_, fun _ _ rq' h => ?_⟩
      · rw [hdec'] at h; cases h; exact Or.inr (Or.inr hq)
      · rw [hdec'] at h; cases h
        intro _ _; exact authQueryOk_det rq hq _
    have hclaim : cmpEntryOk γk L e := by
      intro _ _ rq' h hk'
      rw [hdec'] at h
      cases h
      exact absurd hk' hoth.2.1
    have hsh : entryShapeOn γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, hdec', ⟨id, hid⟩, Or.inr (Or.inr hq)⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hlead := primaryStamp_other (GF := GF) γ.raft.cl rq hoth.2.2.2.2.1
    ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
    ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
      (Or.inl hau) $$ Hw Hecl
      HentryLead
    ihave HG := kvGrantDepM_snoc_keep γk L e (entryRevGrantId_nonGrant _ e (fun _ rq' h' => by
      rw [hdec'] at h'; cases h'; exact hoth.2.2.1))
      (by unfold kvModelSt; rw [hent, hentL]) $$ HG
    ihave #Hrl := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
      monoListLbOwn_get _ _ _) $$ HL
    ihave #HrlL := monoListLbOwn_le L (List.prefix_append L [e]) $$ Hrl
    imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (authQueryOk_notAlarm hq))) $$ Heo with Heo
    imod Hclose $$ [HL Hσ Hh HG Heo] with -
    · inext
      iexists L ++ [e]
      rw [hent, hentL, hadm]
      iframe HL Hσ Hh Hw' HG Heo
      ipureintro
      exact kvInvOn_facts_snoc γ γk L e Hok hidx' hc hclaim (by omega) (fun h => by rw [hau] at h; cases h)
    imodintro
    iintro !>
    iunfold reqLbRes
    iexists L
    iframe HrlL
    ipureintro; exact ⟨Hpre, rfl, rfl⟩

/-- **A proposal's update in the mode `on`, from the mode-`on` KV invariant** (`kv_prop_au`'s; see
the header): for data claimed under the request's id. -/
theorem kv_prop_au_on (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (hm : apply.HeaderModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ [])
    (hdec : apply.irrDecode d = some (apply.withHeader rq₀ hm))
    (hk : reqDataOk d (apply.withHeader rq₀ hm)) (id : w64) (γf : GName)
    (hid : apply.irrId (apply.withHeader rq₀ hm) = some id)
    (ha : attrIdOk γ.raft.cfg (apply.withHeader rq₀ hm)) (E : CoPset) (hE : ↑kvN ⊆ E)
    (hau : γk.au = true) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ □ Gb hm -∗
      primaryStamp γ.raft.cl (apply.withHeader rq₀ hm) -∗ reqPropOkOn γ γk Gb rq₀ hm Qr ={E}=∗ srvPropAu1 γ d Qr := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hcl #Hreg #Hgb #Hlead Hok
  have hsh : ∀ e : EntryModel, e.typ = W32 0 → e.data = d → rqShape γk.lm (apply.withHeader rq₀ hm) →
      entryShapeOn γk.lm e := by
    intro e het hed hs
    refine ⟨fun _ => Or.inr ⟨(apply.withHeader rq₀ hm), by rw [hed]; exact hdec, ⟨id, hid⟩,
      Or.inl hs⟩, fun h => absurd het h⟩
  have hng : ∀ e : EntryModel, e.data = d →
      apply.dispatchKind (apply.withHeader rq₀ hm) ≠ .leaseGrant →
      entryRevGrantId γk.lm e = none := fun e hed hk =>
    entryRevGrantId_nonGrant _ e (fun _ rq' h' => by rw [hed, hdec] at h'; cases h'; exact hk)
  ihave #Hecl : iprop(∀ e : EntryModel, ⌜e.data = d⌝ -∗ entryClaim γk.ids e) $$ []
  · iintro %e %hed
    iunfold entryClaim
    iright
    iexists (apply.withHeader rq₀ hm), id, γf, γk.ids.key
    rw [hed]
    iunfold idClaim at Hcl
    iframe Hcl Hreg
    ipureintro; exact ⟨hdec, hid⟩
  iunfold reqPropOkOn at Hok
  icases Hok with (⟨%Hno, #Hdp⟩ | ⟨%op, %Q, %γc, %γg, %τ0, %L₀, %Hop, #Hτ, #HL₀, Hau, Hgo⟩ | Had)
  · -- no KV write: the state kept, granted or refused
    obtain ⟨hplain, hnw, hshape, hQr⟩ := Hno
    subst hQr
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, -⟩
    have HkvM := kvMainN_sub_of hE
    have HkvM' := kvMainN_sub_of kvN_raftN
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists L
    iframe HL
    isplit
    · iintro HL
      imod Hmask with -
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
      imod Hmask with -
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hent : kvModel γk (L ++ [e]) = kvModel γk L :=
        kvModelOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec)
          (plainP_noAdmin (apply.withHeader rq₀ hm) hplain) hnw
      have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L :=
        kvLeasesOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec)
          (plainP_noAdmin (apply.withHeader rq₀ hm) hplain) hnw
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e (hsh e het hed (rqShape_mono _ _ hshape))
        (fun h => absurd het h) (entryPutsOk_of_data e d _ hed hdec hk) (attrEntryOk_of _ e d _ hed hdec ha) (Or.inl hau) $$ Hw (Hecl $$ %e %hed)
        HentryLead
      ihave HG := kvGrantDepM_snoc_keep_on γk hau L e (hng e hed (by first
        | exact plainP_nonGrant γk.lm _ hplain
        | exact adminKindOk_nonGrant _ hadm.1)) $$ HG
      ihave Heo := (eoGsInvK_snocK_alarm (GF := GF) γk L e (apply.withHeader rq₀ hm) Hok.2.2.2.2.2.2.2.1
        (by rw [hed]; exact hdec)) $$ Hdp Heo
      imod Heo
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext
        iexists L ++ [e]
        rw [hent, hentL]
        rw [admStates_snoc_noadmin γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec)
          (plainP_noAdmin (apply.withHeader rq₀ hm) hplain)]
        iframe HL Hσ Hh Hw' HG Heo
        ipureintro
        exact kvInvOn_facts_snoc γ γk L e Hok hidx'
          (commitOkOn_plainP _ _ _ _ L e d (apply.withHeader rq₀ hm) hed hdec hplain)
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (plainP_nonCmp _ hplain)) (by omega)
          (fun h => by rw [hau] at h; cases h)
      imodintro
      iintro !>
      itrivial
  · -- a write (auth-lease S3b: plain or leased, a grant or a revocation), with its client's update
    -- fired at most once, when granted
    obtain ⟨hplain, hop, hshape, hQr, hcl0⟩ := Hop
    replace hplain : writePropOk γk.lm (apply.withHeader rq₀ hm) := hplain
    subst hQr
    have hna := writePropOk_noAdmin γk.lm (apply.withHeader rq₀ hm) hplain
    have hk0 : apply.dispatchKind (apply.withHeader rq₀ hm) = .leaseGrant →
        ∀ g, (apply.withHeader rq₀ hm).leaseGrant = some g → g.id ≠ W64 0 := by
      intro hk
      rcases hplain with hp | hg | hr
      · exact absurd hk (plainReqL_nonGrant _ _ hp)
      · exact hg.2.2.2.2
      · exact absurd hk (by rw [hr.2.1]; decide)
    iunfold kvAu1G at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, -, #Hlt, -⟩
    iunfold leaseTimeInvK at Hlt
    icases Hlt with ⟨-, #Hpr, -⟩
    have HkvM := kvMainN_sub_of hE
    have HkvM' := kvMainN_sub_of kvN_raftN
    iinv Hinv with >Hi Hclose
    all_goals try exact HkvM'
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
    -- (step 5) the client's lower bound is a prefix of the log before the entry
    ihave ⟨HL, %HL₀p⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL₀]
    · iframe HL HL₀
    imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hmb
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hmb with -
      imod Hclose $$ [HL Hσ Hh HG Heo] with -
      · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
      imodintro
      iframe Hau Hgo
    · iintro %e ⟨%He, HL⟩
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
      ihave #Hw' := kvWorkOn_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d _ hed hdec hk) (attrEntryOk_of _ e d _ hed hdec ha) (Or.inl hau) $$ Hw (Hecl $$ %e %hed)
        HentryLead
      have hfacts := kvInvOn_facts_snoc γ γk L e Hok hidx'
        (commitOkOn_L _ _ _ _ L e d (apply.withHeader rq₀ hm) hed hdec hplain)
        (cmpEntryOk_nonCmp γk L e d _ hed hdec (writePropOk_nonCmp _ _ hplain)) (by omega)
          (fun h => by rw [hau] at h; cases h)
      have hidxe0 : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.2.1
        omega
      by_cases hcap : cappedAt γk (apply.withHeader rq₀ hm) L
      · -- (#89 step 3 P3) capped at the commit: the capped applier refuses it (`ErrNoSpace`), the client's
        -- update put back unfired, the state kept
        icases Hucl with ⟨Habort, -⟩
        imod Habort $$ [Hc] with -
        · iunfold etcdKV; iexact Hc
        have hcE := capEntry_of_cappedAt γk _ L e het hdata hidxe0 (by rw [hed]; exact hdec) hcap
        have hent : kvModel γk (L ++ [e]) = kvModel γk L := kvModel_snoc_capped γk L e hcE
        have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L := kvLeases_snoc_capped γk L e hcE
        ihave HG := kvGrantDepM_snoc_on γk hau L e d (apply.withHeader rq₀ hm) het hed hdec $$ HG Hgo
        imod Hmb with -
        imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext
          iexists L ++ [e]
          rw [hent, hentL]
          rw [admStates_snoc_noadmin γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna]
          iframe HL Hσ Hh Hw' HG Heo
          ipureintro
          exact hfacts
        imodintro
        iintro !>
        isplitl []
        · iunfold grantedRes
          iright; iright
          ipureintro; exact hcap
        · iunfold grantOutCap
          ileft; ipureintro; exact hcap
      by_cases hg : grantedAt γk (apply.withHeader rq₀ hm) L
      · -- granted: the client's update fires at the commit
        icases Hucl with ⟨-, Hcommit⟩
        isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
        imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
        ihave #Hhl := monoListLbOwn_get γk.hist _ _ $$ Hh
        -- (C2, 2026-12-07) the requested log's lower bound at the grant's prefix `L`
        ihave #Hrl := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
          monoListLbOwn_get _ _ _) $$ HL
        -- (auth-lease S4, the thaw) a grant's id is fresh in the history: the log's grant ids distinct
        ihave HG := kvGrantDepM_snoc_on γk hau L e d (apply.withHeader rq₀ hm) het hed hdec $$ HG Hgo
        ihave ⟨%Hnd, HG⟩ := kvGrantDepM_nodup γk (L ++ [e]) $$ HG
        have hfr : ∀ g, rqRevGrantId γk.lm rq₀ = some g →
            ∀ r ≤ σ.rev, ∀ kv ∈ (σ.at r).kvs, kv.lease ≠ W64 0 → kv.lease ≠ g := by
          intro g hgid
          have hrev : γk.lm = .revocable := by
            unfold rqRevGrantId at hgid
            split at hgid
            · rename_i hc; exact hc.1
            · cases hgid
          have hent : entryRevGrantId γk.lm e = some g := by
            unfold entryRevGrantId
            simp only [het, ↓reduceIte, hed, hdec, Option.bind_some]
            exact hgid
          rw [logRevGrantIds_snoc, hent] at Hnd
          have hg' : g ∉ logRevGrantIds γk.lm L := fun hm' =>
            (List.nodup_append.1 Hnd).2.2 g hm' g (by simp) rfl
          rw [← Hag]
          exact kvStateOf_grant_fresh γk L Hok.2.2.2.2.2.1.2 Hok.2.2.2.2.2.1.1 hrev g hg'
        imod Hcommit $$ [Hc] with HQ
        · iunfold etcdKV
          iframe Hc
          isplitr
          · ipureintro; rw [← Hag]; exact kvRoom_modelOn γk L Hok.2.2.2.2.2.2.2.1
          -- (step 5) the update told its grant, and (5b) the history along `L`
          iunfold writeGrantG
          iexists hm, L
          iframe Hgb
          isplitr
          · iunfold authHistLb; iexact Hhl
          isplitr
          · rw [show γk.rlog = γ.raft.log from Hok.2.2.2.2.2.2.1]
            iapply (monoListLbOwn_le L (List.prefix_append L [e]))
            iexact Hrl
          ipureintro
          exact ⟨HL₀p, hg, Hag, hfr⟩
        imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
        have hidxe : uint.Z γk.c0 < uint.Z e.index := by
          have := Hok.2.2.2.1
          omega
        have hst : kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) = kvOpStep op σ := by
          by_cases hs : revokeSkipped γk.c0 (kvClaim γk L) e
          · -- (claim tie step 1) a client's request carries no claim: never skipped
            exfalso
            obtain ⟨-, -, -, rq', hd', -, hc', -⟩ := hs
            rw [hed, hdec] at hd'
            cases hd'
            exact hc' hcl0
          rw [kvModelOn_snoc_granted γk L e (apply.withHeader rq₀ hm) Hok.2.2.2.2.1 Hok.2.2.2.2.2.1.1 het hdata
            (by rw [hed]; exact hdec) hidxe hna (fun _ => hg) hs
            (capEntry_of_not_cappedAt γk _ L e (by rw [hed]; exact hdec) hcap), Hag]
          unfold kvReqStep; rw [hop]
        imod Hmb with -
        -- (#90 pg67, pg69) the grant's commit output
        have hme : entryRevGrantId γk.lm e = rqRevGrantId γk.lm (apply.withHeader rq₀ hm) := by
          unfold entryRevGrantId; rw [if_pos het, hed, hdec]; rfl
        have hT : kvLeases γk (L ++ [e]) = (kvOpStep op (kvModelSt γk L)).leases := by
          rw [show kvLeases γk (L ++ [e]) =
            (kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e]))).leases from rfl, hst, ← Hag]
          try rfl
        icases Heo with ⟨Heo, Hgs, Hda⟩
        ihave Hda := disarmLogOk_snoc_no (GF := GF) γk L e (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop)) $$ Hda
        imod (eoGsInvK_snocK_grant (GF := GF) γk γ L e (apply.withHeader rq₀ hm) τ0 γg _ promoN_sub_main
          Hok.2.2.2.2.2.2.2.1 (fun P Pr h => kvClaim_eqv γ γk P Pr h Hok.2.2.2.1) Hok.2.2.2.2.2.2.1 hme Hnd
          (grant_lease_in γk L e (apply.withHeader rq₀ hm) op Hok.2.2.2.2.2.1.2 hop hT hme Hnd hk0)
          (fun P x hrev hx => kvLeases_grant_fresh γk P Hok.2.2.2.2.2.1.2 hrev x hx))
          $$ Hpr Hτ HL Heo Hgs with ⟨HL, Heo, Hgs, #Hout⟩
        imod Hclose $$ [HL Hσ Hh HG Heo Hgs Hda] with -
        · inext
          iexists L ++ [e]
          rw [hst]
          rw [admStates_snoc_noadmin γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna]
          iframe HL Hσ Hh Hw' HG Heo Hgs Hda
          ipureintro
          exact hfacts
        imodintro
        iintro !>
        isplitl []; rotate_left
        · iunfold grantOutCap; iright; iexact Hout
        iunfold grantedRes
        ileft
        rw [Hag]
        iframe HQ
        ipureintro; exact ⟨hg, hcap, fun h => kvLeasesOn_none _ _ (h ▸ Hok.1)⟩
      · -- refused: the client's update is put back, nothing fires, the state kept (a grant is
        -- never refused, `grantedAt_grant`)
        have hkv : apply.authKVKind (apply.dispatchKind (apply.withHeader rq₀ hm)) = true :=
          writePropOk_authKV _ op hop (fun h => hg (grantedAt_grant γk _ L h))
        icases Hucl with ⟨Habort, -⟩
        imod Habort $$ [Hc] with -
        · iunfold etcdKV; iexact Hc
        have hent : kvModel γk (L ++ [e]) = kvModel γk L :=
          kvModelOn_snoc_refused γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hna
            hkv hg
        have hentL : kvLeases γk (L ++ [e]) = kvLeases γk L :=
          kvLeasesOn_snoc_refused γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hna
            hkv hg
        ihave HG := kvGrantDepM_snoc_on γk hau L e d (apply.withHeader rq₀ hm) het hed hdec $$ HG Hgo
        imod Hmb with -
        ihave #Hrl := (show srvRLog (GF := GF) γ (L ++ [e]) ⊢ monoListLbOwn γ.raft.log (L ++ [e]) from
          monoListLbOwn_get _ _ _) $$ HL
        ihave #HrlL := monoListLbOwn_le L (List.prefix_append L [e]) $$ Hrl
        imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (reqKVOp_notAlarm hop))) $$ Heo with Heo
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext
          iexists L ++ [e]
          rw [hent, hentL]
          rw [admStates_snoc_noadmin γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna]
          iframe HL Hσ Hh Hw' HG Heo
          ipureintro
          exact hfacts
        imodintro
        iintro !>
        have eo : grantOutK (GF := GF) γk (apply.withHeader rq₀ hm) τ0 γg L = iprop(True) := by
          unfold grantOutK rqRevGrantId
          rw [if_neg (fun h => hg (grantedAt_grant γk _ L h.2))]
        unfold grantOutCap
        rw [eo]
        isplitl []
        · iunfold grantedRes
          iright; ileft
          isplitr
          · ipureintro; exact hg
          iunfold reqLbRes
          iexists L
          iframe HrlL
          ipureintro; exact ⟨HL₀p, rfl, rfl⟩
        · iright; itrivial
  · -- an admin request: the KV state kept, the step determinate at the commit
    icases Had with (%Had | ⟨%Qh, %L₀, %γu, %U, %Had, #HL₀, HU, #HUa⟩ | ⟨%Hcp, %r, %hr, #Hr⟩ | ⟨%L₀, %Hq, #HL₀⟩)
    · -- (C1's A3) an `Authenticate`: needing no admin permission, out of the history
      obtain ⟨hadm, hna0, hQr⟩ := Had
      subst hQr
      imodintro
      unfold srvPropAu1
      iauintro
      unfold atomic_acc
      iunfold kvInv at Hinv
      icases Hinv with ⟨#Hinv, -⟩
      have HkvM := kvMainN_sub_of hE
      have HkvM' := kvMainN_sub_of kvN_raftN
      iinv Hinv with >Hi Hclose
      all_goals try exact HkvM'
      icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
      iintro Hmask
      iexists L
      iframe HL
      isplit
      · iintro HL
        imod Hmask with -
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
        imodintro
        itrivial
      · iintro %e ⟨%He, HL⟩
        imod Hmask with -
        obtain ⟨het, hed, hidx, hsz⟩ := He
        have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
        have hdata : e.data ≠ [] := by rw [hed]; exact hd
        have hidxe : uint.Z γk.c0 < uint.Z e.index := by
          have := Hok.2.2.2.1
          omega
        have hent2 : kvModel γk (L ++ [e]) = kvModel γk L ∧
            kvLeases γk (L ++ [e]) = kvLeases γk L := by
          cases hna : apply.needAdminPermission (apply.withHeader rq₀ hm)
          · -- (C1's A3) an `Authenticate`: no admin step, no write
            have hw : ¬ writeKind (apply.dispatchKind (apply.withHeader rq₀ hm)) := by
              have hk := hadm.1
              unfold apply.adminKindOk at hk
              split at hk <;> simp_all [writeKind]
            exact ⟨kvModelOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna hw,
              kvLeasesOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna hw⟩
          · exact ⟨kvModelOn_snoc_admin γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hidxe
              (adminDispatchKind_of_adminKindOk _ hadm.1 hna),
              kvLeasesOn_snoc_admin γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hidxe
              (adminDispatchKind_of_adminKindOk _ hadm.1 hna)⟩
        have hent := hent2.1
        have hentL := hent2.2
        have hshe : entryShapeOn γk.lm e :=
          ⟨fun _ => Or.inr ⟨(apply.withHeader rq₀ hm), by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inr (Or.inl hadm.1)⟩,
            fun h => absurd het h⟩
        ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
        ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hshe (fun h => absurd het h)
          (entryPutsOk_of_data e d _ hed hdec hk) (attrEntryOk_of _ e d _ hed hdec ha) (Or.inl hau) $$ Hw (Hecl $$ %e %hed)
          HentryLead
        have hc := commitOkOn_admin γk.lm γk.c0 γk.ch0 γk.log0 L e d (apply.withHeader rq₀ hm) hed hdec hadm
        ihave HG := kvGrantDepM_snoc_keep_on γk hau L e (hng e hed (by first
          | exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain)
          | exact adminKindOk_nonGrant _ hadm.1)) $$ HG
        imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (adminKindOk_notAlarm hadm.1))) $$ Heo with Heo
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext
          iexists L ++ [e]
          rw [hent, hentL, admStates_snoc_noadmin γk L e (apply.withHeader rq₀ hm)
            (by rw [hed]; exact hdec) hna0]
          iframe HL Hσ Hh Hw' HG Heo
          ipureintro
          exact kvInvOn_facts_snoc γ γk L e Hok hidx' hc
            (cmpEntryOk_nonCmp γk L e d _ hed hdec (adminKindOk_nonCmp _ hadm.1)) (by omega)
            (fun h => by rw [hau] at h; cases h)
        imodintro
        iintro !>
        iunfold adminPropRes
        ipureintro
        have hs := rolesSorted_kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L hadm.2.2.2
        rw [← kvAuth_unmasked] at hs
        exact ⟨hs, authDet_of_sorted (apply.withHeader rq₀ hm) _ hs hadm.2.2.1⟩
    · -- (5b) needing the admin permission: recorded in the history, its client's update fires
      obtain ⟨hadm, hna0, hQr⟩ := Had
      subst hQr
      imodintro
      unfold srvPropAu1
      iauintro
      unfold atomic_acc
      iunfold kvInv at Hinv
      icases Hinv with ⟨#Hinv, -⟩
      have HkvM := kvMainN_sub_of hE
      have HkvM' := kvMainN_sub_of kvN_raftN
      iinv Hinv with >Hi Hclose
      all_goals try exact HkvM'
      icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
      -- (#101 item 6, S2) the client's lower bound is a prefix of the log before the entry
      ihave ⟨HL, %HL₀p⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL₀]
      · iframe HL HL₀
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
      iintro Hmask
      iexists L
      iframe HL
      isplit
      · iintro HL
        imod Hmask with -
        imod Hclose $$ [HL Hσ Hh HG Heo] with -
        · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
        imodintro
        iframe HU
      · iintro %e ⟨%He, HL⟩
        imod Hmask with -
        obtain ⟨het, hed, hidx, hsz⟩ := He
        have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.2.1 hidx (Or.inl het)
        have hdata : e.data ≠ [] := by rw [hed]; exact hd
        have hidxe : uint.Z γk.c0 < uint.Z e.index := by
          have := Hok.2.2.2.1
          omega
        have hent2 : kvModel γk (L ++ [e]) = kvModel γk L ∧
            kvLeases γk (L ++ [e]) = kvLeases γk L := by
          cases hna : apply.needAdminPermission (apply.withHeader rq₀ hm)
          · -- (C1's A3) an `Authenticate`: no admin step, no write
            have hw : ¬ writeKind (apply.dispatchKind (apply.withHeader rq₀ hm)) := by
              have hk := hadm.1
              unfold apply.adminKindOk at hk
              split at hk <;> simp_all [writeKind]
            exact ⟨kvModelOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna hw,
              kvLeasesOn_snoc_nonwrite γk L e (apply.withHeader rq₀ hm) (by rw [hed]; exact hdec) hna hw⟩
          · exact ⟨kvModelOn_snoc_admin γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hidxe
              (adminDispatchKind_of_adminKindOk _ hadm.1 hna),
              kvLeasesOn_snoc_admin γk L e (apply.withHeader rq₀ hm) het hdata (by rw [hed]; exact hdec) hidxe
              (adminDispatchKind_of_adminKindOk _ hadm.1 hna)⟩
        have hent := hent2.1
        have hentL := hent2.2
        have hshe : entryShapeOn γk.lm e :=
          ⟨fun _ => Or.inr ⟨(apply.withHeader rq₀ hm), by rw [hed]; exact hdec, ⟨id, hid⟩, Or.inr (Or.inl hadm.1)⟩,
            fun h => absurd het h⟩
        ihave #HentryLead := entryLead_data γ.raft.cl e d _ hed hdec $$ Hlead
        ihave #Hw' := kvWorkOn_snoc γ.raft γk L e hshe (fun h => absurd het h)
          (entryPutsOk_of_data e d _ hed hdec hk) (attrEntryOk_of _ e d _ hed hdec ha) (Or.inl hau) $$ Hw (Hecl $$ %e %hed)
          HentryLead
        have hc := commitOkOn_admin γk.lm γk.c0 γk.ch0 γk.log0 L e d (apply.withHeader rq₀ hm) hed hdec hadm
        have hdec' : apply.irrDecode e.data = some (apply.withHeader rq₀ hm) := by
          rw [hed]; exact hdec
        have hsrt := rolesSorted_kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L hadm.2.2.2
        rw [← kvAuth_unmasked] at hsrt
        have hdet := authDet_of_sorted (apply.withHeader rq₀ hm) _ hsrt hadm.2.2.1
        have hfacts := kvInvOn_facts_snoc γ γk L e Hok hidx' hc
          (cmpEntryOk_nonCmp γk L e d _ hed hdec (adminKindOk_nonCmp _ hadm.1)) (by omega)
          (fun h => by rw [hau] at h; cases h)
        by_cases hr : admRec γk (apply.withHeader rq₀ hm) L
        · -- recorded: the history grows by the state after the entry
          have hae := (admEntry_iff_admRec γk L e _ het hdata hdec' hidxe (adminDispatchKind_of_adminKindOk _ hadm.1 hna0)).2 hr
          have hst := admStates_snoc_adm γk L e hae
          have hnext := srvAuthAtLog_snoc_adm γk L e _ het hdata hdec' hidxe (adminDispatchKind_of_adminKindOk _ hadm.1 hna0)
          iunfold srvRLog at HL
          ihave #Hlbe := monoListLbOwn_get γ.raft.log _ (L ++ [e]) $$ HL
          ihave #HlbL := monoListLbOwn_le L (List.prefix_append L [e]) $$ Hlbe
          ihave #HhL := monoListLbOwn_get γk.hist _ (admStates γk L) $$ Hh
          ihave Hha := HUa $$ HU
          iunfold histAu1 at Hha
          imod (fupd_mask_subseteq (kvN_diff_main (⊤ \ ↑srvRaftN))) with Hmb
          ihave Hacc := aupd_aacc $$ Hha
          unfold atomic_acc
          imod Hacc with Hacc
          isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
          icases Hacc with ⟨%hs, Hv, Hucl⟩
          iunfold authHistView at Hv
          imod authHist_halves_update γk _ _ [kvAuth γk (L ++ [e])] $$ Hh Hv
            with ⟨%Heq, Hh, Hv⟩
          subst Heq
          icases Hucl with ⟨-, Hcommit⟩
          isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
          imod Hcommit $$ [Hv] with #HQ
          · iexists hm, L, e
            iframe Hgb
            isplitr
            · iunfold srvReqLogLb; iexact HlbL
            isplitr
            · iunfold srvReqLogLb; iexact Hlbe
            rw [admStates_getLastD, ← hnext]
            iunfold authHistView
            iframe Hv
            ipureintro
            refine ⟨hdec', rfl, hr.1, hdet, ?_⟩
            rw [hst]
          ihave HG := kvGrantDepM_snoc_keep_on γk hau L e (hng e hed (by first
            | exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain)
            | exact adminKindOk_nonGrant _ hadm.1)) $$ HG
          imod Hmb with -
          imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (adminKindOk_notAlarm hadm.1))) $$ Heo with Heo
          imod Hclose $$ [HL Hσ Hh HG Heo] with -
          · inext
            iexists L ++ [e]
            rw [hent, hentL, hst]
            iunfold srvRLog
            iframe HL Hσ Hh Hw' HG Heo
            ipureintro
            exact hfacts
          imodintro
          iintro !>
          iunfold adminPropRes
          iunfold adminRecRes
          iunfold reqLbRes
          iunfold adminRefundRes
          isplitr
          · isplitr
            · isplitr
              · ipureintro; exact ⟨hsrt, hdet⟩
              iunfold authHistLb
              iframe HhL
              ileft
              iframe HQ
              ipureintro; exact hr
            iexists L
            iframe HlbL
            ipureintro; exact ⟨HL₀p, rfl, rfl⟩
          ileft; ipureintro; exact hr
        · -- not recorded: the auth state, and so the history, kept
          have hae : ¬ admEntry γk.c0 (kvAuth γk L) e := fun h =>
            hr ((admEntry_iff_admRec γk L e _ het hdata hdec' hidxe (adminDispatchKind_of_adminKindOk _ hadm.1 hna0)).1 h)
          ihave #HhL := monoListLbOwn_get γk.hist _ (admStates γk L) $$ Hh
          iunfold srvRLog at HL
          ihave #Hlbe := monoListLbOwn_get γ.raft.log _ (L ++ [e]) $$ HL
          ihave #HlbL := monoListLbOwn_le L (List.prefix_append L [e]) $$ Hlbe
          -- the permission is unspent: left for the proposer
          imod (inv_alloc kvResN _ iprop(U ∨ kvResTok γu)) $$ [HU] with #HUi
          · inext; ileft; iexact HU
          ihave HG := kvGrantDepM_snoc_keep_on γk hau L e (hng e hed (by first
            | exact plainReqL_nonGrant _ _ (plainReqL_of_plainReq γk.lm _ hplain)
            | exact adminKindOk_nonGrant _ hadm.1)) $$ HG
          imod (eoGsInvK_snocK (GF := GF) γk L e Hok.2.2.2.2.2.2.2.1
          (entryNoDisarm_of_kind hed hdec (adminKindOk_notAlarm hadm.1))) $$ Heo with Heo
          imod Hclose $$ [HL Hσ Hh HG Heo] with -
          · inext
            iexists L ++ [e]
            rw [hent, hentL, admStates_snoc_other γk L e hae]
            iunfold srvRLog
            iframe HL Hσ Hh Hw' HG Heo
            ipureintro
            exact hfacts
          imodintro
          iintro !>
          iunfold adminPropRes
          iunfold adminRecRes
          iunfold reqLbRes
          iunfold adminRefundRes
          isplitr
          · isplitr
            · isplitr
              · ipureintro; exact ⟨hsrt, hdet⟩
              iunfold authHistLb
              iframe HhL
              iright
              ipureintro; exact hr
            iexists L
            iframe HlbL
            ipureintro; exact ⟨HL₀p, rfl, rfl⟩
          iright; iexact HUi
    · -- (the `cmp` removal's Stage B) a compaction (`reqPropOkOn`'s compaction form): N3 3a-ii's on-mode
      -- proposal update
      obtain ⟨hcp, hs, hQ⟩ := Hcp
      subst hQ
      iapply (kv_prop_au_cmp_on γ γk d (apply.withHeader rq₀ hm) hdec hk id γf hid ha E hE r hr ⟨hcp, hs⟩)
        $$ Hinv Hcl Hreg Hr
    · -- (#102 item 5) an auth query
      obtain ⟨hq, hQ⟩ := Hq
      subst hQ
      iapply (kv_prop_au_query_on γ γk d (apply.withHeader rq₀ hm) hdec hk id γf hid ha E hE hau L₀ hq)
        $$ Hinv Hcl Hreg HL₀

/-- **A result predicate of the mode-`on` model of the log is one the server's two logs agree on**
(2026-10-27; `kv_qinv`'s): the mode-`on` KV invariant keeps the start's consistent index at most
the start index (`kvRaftOfOn_eqv`), and so the auth history (`admStates_eqv`), the alarm set (`kvAlarms_eqv`) and the
claim (`kvClaim_eqv`; #90 pg69: `grantOutK`'s). -/
theorem kvOn_qinv (γ : ServerRaftNames) (γk : KVNames)
    (Q : OnState → List auth.AuthState → AlarmSet → w64 → IProp GF) :
    ⊢ kvInv (GF := GF) γ γk -∗
      srvQInv γ (fun L => Q (kvFold γk L) (admStates γk L) (kvAlarms γk.c0 L) (kvClaim γk L)) := by
  iintro #Hinv
  iunfold srvQInv
  iintro !> %A %B %Hab #HA
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  imod Hclose $$ [HL Hσ Hh HG Heo] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
  imodintro
  inext
  rw [← kvFold_eqv γ γk A B Hab Hok.2.2.2.1, ← admStates_eqv γ γk A B Hab Hok.2.2.2.1,
    ← kvAlarms_eqv γ γk.c0 A B Hab Hok.2.2.2.1, ← kvClaim_eqv γ γk A B Hab Hok.2.2.2.1]
  iexact HA

/-- The result predicates `reqPropOkOn` admits are of the mode-`on` model of the log, so the two
logs agree on them (2026-10-27). -/
theorem reqPropOkOn_qinv (γ γl : ServerRaftNames) (γk : KVNames)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (hm : apply.HeaderModel)
    (Qr : List EntryModel → IProp GF) :
    reqPropOkOn (GF := GF) γl γk Gb rq₀ hm Qr ⊢
      reqPropOkOn γl γk Gb rq₀ hm Qr ∗ (kvInv γ γk -∗ srvQInv γ Qr) := by
  iintro Hok
  ihave %Hsh : ⌜∃ Q : OnState → List auth.AuthState → AlarmSet → w64 → IProp GF,
      Qr = fun L => Q (kvFold γk L) (admStates γk L) (kvAlarms γk.c0 L) (kvClaim γk L)⌝ $$ [Hok]
  · iunfold reqPropOkOn at Hok
    icases Hok with (⟨%Hno, -⟩ | ⟨%op, %Q, %γc, %γg, %τ0, %L₀, %Hop, -⟩ | (%Had | ⟨%Qh, %L₀, %γu, %U, %Had, -⟩ | ⟨%Hc, -⟩ | ⟨%L₀, %Hq, -⟩))
    · ipureintro; exact ⟨fun _ _ _ _ => iprop(True), Hno.2.2.2⟩
    · ipureintro
      refine ⟨fun x hs al c => iprop(((⌜kvGrantedL x.1 (mvcc.leaseItemsOf (mvcc.stateAfter x.2.1))
          (apply.withHeader rq₀ hm) ∧
          ¬ (alarmHas al alarmTyNoSpace = true ∧ apply.cappedRefuses (apply.withHeader rq₀ hm) = true) ∧
          (γk.lm = .none → x.2.2 = [])⌝ ∗
        kvRes γc Q (kvStateOf x.2.1 x.2.2)) ∨
        (⌜¬ kvGrantedL x.1 (mvcc.leaseItemsOf (mvcc.stateAfter x.2.1)) (apply.withHeader rq₀ hm)⌝ ∗
          ∃ Lr : List EntryModel, monoListLbOwn γl.raft.log Lr ∗
            ⌜L₀ <+: Lr ∧ kvFold γk Lr = x ∧ admStates γk Lr = hs⌝) ∨
        ⌜alarmHas al alarmTyNoSpace = true ∧ apply.cappedRefuses (apply.withHeader rq₀ hm) = true⌝) ∗
        (⌜alarmHas al alarmTyNoSpace = true ∧ apply.cappedRefuses (apply.withHeader rq₀ hm) = true⌝ ∨
          grantOutKAt γk (apply.withHeader rq₀ hm) τ0 γg (kvStateOf x.2.1 x.2.2) c)), ?_⟩
      rw [Hop.2.2.2.1]; rfl
    · ipureintro
      refine ⟨fun x _ _ _ => iprop(⌜rolesSorted x.1 ∧ authDet (apply.withHeader rq₀ hm) x.1⌝), ?_⟩
      rw [Had.2.2]; rfl
    · ipureintro
      refine ⟨fun x hs _ _ => iprop(((⌜rolesSorted x.1 ∧ authDet (apply.withHeader rq₀ hm) x.1⌝ ∗
        authHistLb γk hs ∗ ((⌜auth.adminOk x.1 (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
            adminNext (apply.withHeader rq₀ hm) x.1 ≠ x.1⌝ ∗ □ Qh hs) ∨
          ⌜¬ (auth.adminOk x.1 (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
            adminNext (apply.withHeader rq₀ hm) x.1 ≠ x.1)⌝)) ∗
        (∃ Lr : List EntryModel, monoListLbOwn γl.raft.log Lr ∗
          ⌜L₀ <+: Lr ∧ kvFold γk Lr = x ∧ admStates γk Lr = hs⌝)) ∗
        (⌜auth.adminOk x.1 (some (auth.authInfoM (apply.principalOf (apply.withHeader rq₀ hm)))) ∧
            adminNext (apply.withHeader rq₀ hm) x.1 ≠ x.1⌝ ∨ inv kvResN iprop(U ∨ kvResTok γu))), ?_⟩
      rw [Had.2.2]; rfl
    · ipureintro; exact ⟨fun _ _ _ _ => iprop(True), Hc.2.2⟩
    · ipureintro
      refine ⟨fun x hs _ _ => iprop(∃ Lr : List EntryModel, monoListLbOwn γl.raft.log Lr ∗
        ⌜L₀ <+: Lr ∧ kvFold γk Lr = x ∧ admStates γk Lr = hs⌝), ?_⟩
      rw [Hq.2]; rfl
  obtain ⟨Q, rfl⟩ := Hsh
  iframe Hok
  iintro #Hinv
  iapply kvOn_qinv γ γk Q $$ Hinv

end lemmas

end EtcdGrove
end Perennial
