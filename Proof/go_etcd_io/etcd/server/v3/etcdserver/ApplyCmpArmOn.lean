/-
**The apply thread's compaction arm over the auth-on model** (the no-mode plan's N3, milestone 3a-i,
2026-11-29; `notes/nomode-n3.md`): the facts the auth-on apply proofs (`EtcdServer.apply.wp_proofOn`,
`applyEntryNormal`'s) will need of a committed compaction entry once the auth-on stack takes the logs of
a cluster in its compaction mode (milestone 3a-ii wires them; 3b lets the auth-on invariant hold them).
The counterparts of `ApplyCmpArm.lean`'s auth-off arm: a compaction leaves the KV fold (its log, lease
table, auth state and admin history: `kvEntryOn_cmp`, `kvFold_snoc_cmp`, `admStates_snoc_cmp`), its raft
entry's step keeps the chain and the applied log (`batchStep_cmp`, at any chain), and at the auth-on
start chain `alarmChain true false false` it is applied (`dispatchStep_startOn_cmp`) with a result that
is not `ErrNoSpace`'s (`applyResultIs_notNoSpace_cmpOn`). `applyEntryNormal.wp_proofOn`'s compaction
arms use them (3a-ii).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **A compaction entry keeps the auth-on model's state** (auth state, log and table): it needs no
admin permission and writes nothing (`kvEntryOn_nonwrite`). -/
theorem kvEntryOn_cmp (c₀ : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    kvEntryOn c₀ ch s m = s :=
  kvEntryOn_nonwrite c₀ ch s m rq hdec hc.2.2 (compactPropOk_nonwrite rq hc)

/-- **A compaction entry leaves the KV fold**: the committed log with it has the fold's state of the
log without it. -/
theorem kvFold_snoc_cmp (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    kvFold γk (L ++ [m]) = kvFold γk L := by
  rw [kvFold_snoc]; exact kvEntryOn_cmp _ _ _ m rq hdec hc

theorem kvModel_snoc_cmp (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    kvModel γk (L ++ [m]) = kvModel γk L := by
  unfold kvModel; rw [kvFold_snoc_cmp γk L m rq hdec hc]

theorem kvLeases_snoc_cmp (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    kvLeases γk (L ++ [m]) = kvLeases γk L := by
  unfold kvLeases; rw [kvFold_snoc_cmp γk L m rq hdec hc]

theorem kvAuth_snoc_cmp (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    kvAuth γk (L ++ [m]) = kvAuth γk L := by
  unfold kvAuth; rw [kvFold_snoc_cmp γk L m rq hdec hc]

/-- A compaction is no admin entry: its request needs no admin permission, so its kind is not an
admin dispatch kind. -/
theorem not_admEntry_cmp (c₀ : w64) (st : auth.AuthState) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    ¬ admEntry c₀ st m := by
  rintro ⟨-, -, rq', hdec', -, hk, -⟩
  rw [hdec] at hdec'
  cases hdec'
  rw [adminDispatchKind_of_needAdmin_false rq hc.2.2] at hk
  cases hk

/-- **A compaction entry adds nothing to the auth history** (`admStates`). -/
theorem admStates_snoc_cmp (γk : KVNames) (L : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq) :
    admStates γk (L ++ [m]) = admStates γk L :=
  admStates_snoc_other γk L m (not_admEntry_cmp _ _ m rq hdec hc)

/-- **A raft entry's step on a compaction keeps the chain and the applied log**, at any chain (the
auth-off arm's `batchStep_plainM`, its compaction branch, without the chain premise). -/
theorem batchStep_cmp (c₀ : w64) (m : EntryModel) (x x' : apply.ApplyKV)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hc : compactPropOk rq)
    (h : batchStep c₀ m x x') :
    x'.chain = x.chain ∧ x'.log = x.log := by
  unfold batchStep at h
  rw [if_pos ht] at h
  obtain ⟨out, h⟩ := h
  unfold entryStep at h
  rw [if_neg hd] at h
  obtain ⟨rq', id, hdec', -, h⟩ := h
  rw [hdec] at hdec'
  cases hdec'
  exact applyStep_cmp rq hc _ x x' out h

/-- **An admitted admin request is no compaction** (`adminKindOk` admits only admin kinds). -/
theorem adminKindOk_nonCmp (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.dispatchKind rq ≠ .compaction := by
  intro hk
  unfold apply.adminKindOk at h
  split at h <;> simp_all

/-- **A compaction in M2's scope is one the generic apply arms cover** (N3 3a-ii;
`applyEntryNormal`'s `plainOrCmpG_of_entryOn` for `plainEntryOn`'s compaction disjunct): `plainOrCmp`'s
compaction, and no admin request. -/
theorem plainOrCmpG_of_cmpOn (lm : lease.Mode) (rq : apply.IRRModel) (hc : compactPropOk rq) :
    (plainOrCmpG lm rq ∨ kvCover rq) ∧ ¬ apply.adminKindOk rq :=
  ⟨Or.inl (Or.inl (Or.inr hc)), fun h => adminKindOk_nonCmp rq h hc.1.1⟩

/-- **A compaction dispatched at the auth-on start's chain is applied** (the auth layer does not
check a compaction, `authChecks`; the chain reaches the backend). -/
theorem dispatchStep_startOn_cmp (rq : apply.IRRModel) (hc : compactPropOk rq) (log : mvcc.Log)
    (o : apply.Outcome) (h : apply.dispatchStep (apply.alarmChain true false false) rq true log o) :
    o = .applied log false := by
  have hk := hc.1.1
  have hna := hc.2.2
  unfold apply.dispatchStep at h
  simp only [hk, apply.preV3Kind, apply.storeKind, Bool.false_eq_true, _root_.false_or,
    _root_.or_false, ↓reduceIte] at h
  simp [apply.alarmChain, apply.baseChain, apply.chainStep, apply.authChecks, apply.cappedRejects,
    apply.corruptRejects, apply.backendStep, hk, hna] at h
  exact h

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`apply.Apply`'s result on a compaction at the auth-on start's chain** (given back): `nil`, or its
`Err` is not `ErrNoSpace`'s (`applyResultIs_notNoSpace_M`'s compaction case, at the chain with the auth
layer). -/
theorem applyResultIs_notNoSpace_cmpOn (rq : apply.IRRModel) (x x' : apply.ApplyKV) (ar : Loc)
    (out : apply.ApplyOut) (hc : compactPropOk rq)
    (hch : x.chain = apply.alarmChain true false false)
    (hs : apply.applyStep rq true x x' out) :
    go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars (GF := GF) ⊢
      apply.applyResultIs rq true x.log ar out -∗
      apply.applyResultIs rq true x.log ar out ∗
      (⌜ar = null⌝ ∨ ∃ err : GoInterface,
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
        notNoSpaceErr err) := by
  iintro #Hv H
  cases out with
  | skipped => exact absurd hs.1 (by rw [hc.2.1]; decide)
  | rejected => exact absurd hs.1 (by rw [hc.2.2]; decide)
  | dispatched o skip =>
    obtain ⟨-, hd, -, -⟩ := hs
    rw [hch] at hd
    have ho := dispatchStep_startOn_cmp rq hc x.log o hd
    simp only [apply.applyResultIs, apply.dispatchResult, _root_.or_true, ↓reduceIte]
    icases H with ⟨%hnn, %v, #Hvv, Hans, #HeI⟩
    ihave ⟨Hans, #Hn⟩ := dispatchAnswer_notNoSpace_cmp rq x.log skip v.Resp' v.Err' v.Trace' o x.log
      hc.1.1 ho $$ Hv Hans
    isplitl [Hans]
    · isplitr
      · ipureintro; exact hnn
      iexists v
      iframe Hvv Hans HeI
    iright
    iexists v.Err'
    iframe Hn
    iapply apply.result_err_ro
    iexact Hvv

/-- **The certificates `apply.Apply` asks of a compaction, with auth on** (N3 3a-ii; `kv_certPre_keep`'s
counterpart): every outcome leaves the log (`chainStep_cmp_log`), which has the mode's raft witness. -/
theorem kv_certPre_cmpOn (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (hNx : E.Nx = kvNxOn γ γk) (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log)
    (hc : compactPropOk rq) :
    kvNxOn (GF := GF) γ γk log ⊢ apply.certPre E c rq log := by
  iintro #Hc
  unfold apply.certPre
  imodintro
  iintro %oc %hs
  rw [apply.chainStep_cmp_log rq hc.1.1 hc.2.2 log c oc hs, hNx]
  iexact Hc

/-- **The compaction's claim from the auth-on KV invariant** (N3 m3a-ii; `kv_entry_claim`'s
counterpart over `kvInvOn`'s `cmpLogOk`): an entry `m` of the committed log after `A` gets its claim
(`cmpEntryOk`), at the invariant's compaction mode. The auto-compactor's entries (an empty principal:
the auth layer checks no permission of a compaction) are covered as any other: the claim is the
committer's, not the requester's. At `⊤`, as `kv_log_plain_on`. -/
theorem kv_entry_claim_on (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (m : EntryModel) :
    ⊢ kvInvOn (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ (A ++ [m]) ={⊤}=∗
      ⌜cmpEntryOk γk γk.cmp A m⌝ := by
  iintro #Hinv #Hr #HB
  iunfold kvInvOn at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod srvRLog_lb γ (⊤ \ ↑kvN) (mask_ndot_ne' nroot "raft_commit" "server_kv" (by decide))
    L (A ++ [m]) $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave %HBi := srvRLogLb_idx γ (A ++ [m]) $$ HB
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  obtain ⟨-, -, -, hc0, -, -, -, -, -, hcl⟩ := Hok
  exact cmpEntryOk_transfer γ γk γk.cmp A L m HBi Hp.1 Hp.2.1 Hp.2.2 hc0 hcl

/-- **A revision of the auth-on KV model of a committed prefix is reached** (N3 3a-ii;
`kv_revLbZ_of_rlogLb`'s counterpart, over `kvInvOn`'s tie `γk.rlog = γ.raft.log` and `c0 ≤ ai0`). -/
theorem kv_revLbZ_of_rlogLb_on (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (n : Int)
    (hn : n < (kvModel γk A).length) :
    ⊢ kvInvOn (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗ kvRevLbZ γk n := by
  iintro #Hinv #Hr #HA
  imod (srvReqLogLb_of_rlogLb γ ⊤ (fun _ _ => CoPset.mem_full) A) $$ Hr HA with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInvOn at Hinv
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  have hm := (kvModel_eqv γ γk A L₀ Heqv Hok.2.2.2.1).1
  iunfold kvRevLbZ
  iexists L₀
  isplitr
  · rw [Hok.2.2.2.2.2.2.1]; iunfold srvReqLogLb at HL0; iexact HL0
  ipureintro; rw [← hm]; exact hn

/-- **The committed log's compaction revision is the store's permit, with auth on** (N3 3a-ii;
`crevOf_permit`'s counterpart, `kvCpOk` whole): `-1`, or the revision of a committed compaction, whose
claim (`kv_entry_claim_on`) puts it at a positive revision at least the retention below the model before
it, which the cluster reached (`kv_revLbZ_of_rlogLb_on`), in the compaction mode (the claim's). -/
theorem crevOf_cpOk_on (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) :
    ⊢ kvInvOn (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗ kvCpOk γk (crevOf γk A) := by
  suffices h : ∀ L : List EntryModel, ⊢ kvInvOn (GF := GF) γ γk -∗ srvRaftLogInv γ -∗
      srvRLogLb γ L.reverse ={⊤}=∗ kvCpOk γk (crevOf γk L.reverse) by
    have := h A.reverse; rw [List.reverse_reverse] at this; exact this
  intro L
  induction L with
  | nil =>
    iintro - - -
    imodintro
    iunfold kvCpOk
    isplitl
    · ileft; ipureintro; rfl
    · ipureintro; intro _; rfl
  | cons m L ih =>
    rw [List.reverse_cons]
    generalize L.reverse = B at ih ⊢
    iintro #Hinv #Hr #HA
    ihave #HB : srvRLogLb (GF := GF) γ B $$ []
    · iapply srvRLogLb_mono γ B (B ++ [m]) (List.prefix_append _ _) $$ HA
    imod ih $$ Hinv Hr HB with Hih
    imod kv_entry_claim_on γ γk B m $$ Hinv Hr HA with %Hcl
    rw [crevOf_snoc]
    rcases kvCrevEntry_cases γk.c0 γk.ch0 (crevOf γk B) m with heq | ⟨rq, r, ht, hd, hdec, hk, hrc, heq⟩
    · rw [heq]; imodintro; iexact Hih
    · obtain ⟨hcm, hc, hrl⟩ := Hcl ht hd rq hdec hk
      have h1 : 1 ≤ sint.Z r := by
        obtain ⟨⟨-, r', hr', h1⟩, -⟩ := hc
        rw [hrc] at hr'; cases hr'; exact h1
      have h2 := hrl r hrc
      rw [heq]
      imod kv_revLbZ_of_rlogLb_on γ γk B (sint.Z r + γk.cret) h2 $$ Hinv Hr HB with #Hlb
      imodintro
      iunfold kvCpOk
      isplitl
      · iright
        iunfold kvCmpPermit
        isplitr
        · ipureintro; omega
        iexact Hlb
      · ipureintro; intro h; rw [hcm] at h; cases h

end lemmas

end EtcdGrove
end Perennial
