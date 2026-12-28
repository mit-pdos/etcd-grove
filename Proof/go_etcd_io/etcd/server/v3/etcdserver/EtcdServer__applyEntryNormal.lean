/-
Proof of `Spec/EtcdServer__applyEntryNormal.lean`. Lean-first (no Rocq counterpart).

`wp_proofOn` (the auth plan's E3o) proves `specOn`, the step with auth on: the mode-off proof's
structure, with the mode-`on` model (`kvEntryOn`, `kvAppliedOn`) and three applications of an entry
with data: a KV request through the latest-state triple (`apply.Apply.kvSpecL`, the verdict at the
auth row's history, lent out of the row by `auth.ownFuT_lend`), a cluster request through
`apply.Apply.spec` (the log kept), an admin request through the auth row's admin steps
(`adminEntryOn.spec`, the row's history one admin step later).

The replay (`v3` false, R2d'a, Q23 (a), 2026-11-06; until then `ApplyEntryNormalR.lean`'s
`wp_proofRepOff`/`wp_proofRepOn` of two separate specs): `apply.Apply`'s premises that only
`dispatch`'s `v3` cases read are guarded by `v3` (Q22 (1) (a)), so the replay gives them nothing; the
rest buckets at the backend's table (`srvRestRp`) are `apply.Apply`'s `E.RO`, half and ids, and come
back with the attribute write (`restEntryV2`).
-/
module

public import Proof.AbstractBullets
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NoSpaceRaise
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachTok
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTransfer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ILLease
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberKit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalAdminOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalRevokeOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalMaskedOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryReplay
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.pkg.v3.idutil.Lemmas
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntryNormal
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetTerm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__ConsistentIndex
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex__SetConsistentIndex
public import Spec.go_etcd_io.etcd.pkg.v3.notify.Notifier__Notify
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__isLeader
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ElectionTimeout
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.Apply
public import Spec.errors.Is
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm.AlarmStore__Get
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Logger
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Error
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__GoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GoAttachTok
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArmOn
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryInstalled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyRec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.UberOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LrLend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalPrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryLinkOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EntryArmsCap
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -19% of this module's CPU (2026-12-22; notes/STATUS.md, "Build performance (2026-12-22)").
set_option abstractBullets 20

set_option linter.unusedSectionVars false
-- (perf, 2026-12-16) the unused-variables linter walked this file's long proofs for seconds on the build's critical path
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.storage

section lemmas
variable [GooseExts]

/-- (auth-lease S3a rev 7; S3a2 §4) **A non-admin entry of the auth-on log at the lease mode `lm`** is one the
generic apply arms cover (`plainOrCmpG lm`: plain, an admitted grant or revocation) or a leased put or
transaction (read through `kvCover`'s facts), and no admin one. -/
theorem plainOrCmpG_of_entryOn (lm : lease.Mode) (rq : apply.IRRModel)
    (h : plainReqL lm rq ∨ grantPropOk lm rq ∨ revokePropOk lm rq ∨ primaryPropOk rq ∨ alarmPropOk rq) :
    ((plainOrCmpG lm rq ∨ kvCover rq) ∨ alarmPropOk rq) ∧ ¬ apply.adminKindOk rq := by
  rcases h with hpL | hg | hr | hl | hal
  · have hpk := (plainReqL_facts lm rq hpL).2.2
    refine ⟨Or.inl ?_, fun h => adminKindOk_notPutget rq h hpk⟩
    rcases plainReqL_cases lm rq hpL with hp | -
    · exact Or.inl (Or.inl (Or.inl hp.1))
    · exact Or.inr (kvCover_of_plainReqL lm rq hpL)
  · exact ⟨Or.inl (Or.inl (Or.inr (Or.inl hg))), fun h => adminKindOk_nonGrant rq h hg.2.1⟩
  · exact ⟨Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hr)))), fun h => adminKindOk_nonRevoke rq h hr.2.1⟩
  · refine ⟨Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hl)))), fun h => ?_⟩
    have hk := hl.1
    unfold apply.adminKindOk at h
    rw [hk] at h
    exact h
  · -- (#89 P3) an alarm request: no admin one
    refine ⟨Or.inr hal, fun h => ?_⟩
    unfold apply.adminKindOk at h
    rw [hal.1] at h
    exact h

/-- **A request of no query kind is no auth query** (#102 item 5). -/
theorem authQueryOf_none_of_kind (rq : apply.IRRModel)
    (h : ∀ k, (k = .authUserGet ∨ k = .authUserList ∨ k = .authRoleGet ∨ k = .authRoleList ∨ k = .authStatus) →
      apply.dispatchKind rq ≠ k) : apply.authQueryOf rq = none := by
  unfold apply.authQueryOf
  cases hk : apply.dispatchKind rq <;> first | rfl | exact absurd hk (h _ (by simp))

theorem authQueryOf_none_of_eq (rq : apply.IRRModel) {k : apply.ReqKind} (hk : apply.dispatchKind rq = k)
    (h : k ≠ .authUserGet ∧ k ≠ .authUserList ∧ k ≠ .authRoleGet ∧ k ≠ .authRoleList ∧ k ≠ .authStatus) :
    apply.authQueryOf rq = none := by
  subst hk
  apply authQueryOf_none_of_kind
  rintro k (rfl | rfl | rfl | rfl | rfl)
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2

theorem authQueryOf_none_of_putget (rq : apply.IRRModel) (h : putgetKind (apply.dispatchKind rq)) :
    apply.authQueryOf rq = none := by
  rcases h with h | h | h | h | h <;> exact authQueryOf_none_of_eq rq h (by decide)

theorem authQueryOf_none_of_admin (rq : apply.IRRModel) (h : apply.adminKindOk rq) : apply.authQueryOf rq = none := by
  apply authQueryOf_none_of_kind
  rintro k (rfl | rfl | rfl | rfl | rfl) hk <;> unfold apply.adminKindOk at h <;> rw [hk] at h <;> exact h

theorem not_authQueryOk_of_none {rq : apply.IRRModel} (h : apply.authQueryOf rq = none) : ¬ apply.authQueryOk rq := by
  intro h'
  have h1 := h'.1
  rw [h] at h1
  exact absurd h1 (by decide)

/-- An entry the generic apply arms cover is no auth query. -/
theorem authQueryOf_none_of_plainG (lm : lease.Mode) (rq : apply.IRRModel) (h : (plainOrCmpG lm rq ∨ kvCover rq) ∨ alarmPropOk rq) :
    apply.authQueryOf rq = none := by
  have hc : kvCover rq → apply.authQueryOf rq = none := by
    intro h
    apply authQueryOf_none_of_kind
    rintro k (rfl | rfl | rfl | rfl | rfl) hk <;> unfold kvCover at h <;> rw [hk] at h <;> exact h
  rcases h with (((h | h) | h | h | h) | h) | h
  · exact hc (kvCover_of_plainCover rq h)
  · exact authQueryOf_none_of_eq rq h.1.1 (by decide)
  · exact authQueryOf_none_of_eq rq h.2.1 (by decide)
  · exact authQueryOf_none_of_eq rq h.2.1 (by decide)
  · exact authQueryOf_none_of_eq rq h.1 (by decide)
  · exact hc h
  · exact authQueryOf_none_of_eq rq h.1 (by decide)

/-- An admin request is no alarm request. -/
theorem adminKindOk_nonAlarm (rq : apply.IRRModel) (h : apply.adminKindOk rq) : apply.dispatchKind rq ≠ .alarm := by
  intro hk; unfold apply.adminKindOk at h; rw [hk] at h; exact h

/-- An auth query is no alarm request. -/
theorem authQueryOk_nonAlarm (rq : apply.IRRModel) (h : apply.authQueryOk rq) : apply.dispatchKind rq ≠ .alarm :=
  fun hk => not_authQueryOk_of_none (authQueryOf_none_of_eq rq hk (by decide)) h

/-- A request of `kvCover` is no alarm request. -/
theorem kvCover_nonAlarm (rq : apply.IRRModel) (h : kvCover rq) : apply.dispatchKind rq ≠ .alarm := by
  intro hk; unfold kvCover at h; rw [hk] at h; exact h

/-- **`Apply`'s rest image at `v3 = false`** (R2d'a A3, DRAFT): the request's attribute write
(`restAfter … false`), whatever the outcome, for a request of a committed entry's shape. -/
theorem restOutA_false (lm : lease.Mode) (rq : apply.IRRModel) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (T : List w64) (t : w64) (r : apply.RestM)
    (hp : (plainOrCmpG lm rq ∨ kvCover rq) ∨ alarmPropOk rq)
    (hs : apply.applyStep rq false x x' out) :
    apply.revokeRestA T rq false out (apply.grantRestA t rq false out (apply.restOut rq false out r)) =
      apply.restAfter rq false r := by
  have hro : apply.restOut rq false out r = apply.restAfter rq false r := by
    rcases hp with hp | hal
    · exact restOut_plainOrCmpG lm rq false x x' out r hp hs
    · -- (#89 P3) an alarm request writes nothing without `v3`
      obtain ⟨h1, h2⟩ := apply.dispatchKind_alarm_cluster hal.1
      have hr := apply.restAfter_noAlarm_noV3 rq r h1 h2
      cases out <;> simp [apply.restOut, hr]
  rw [hro]
  cases out <;> simp [apply.revokeRestA, apply.grantRestA, apply.revokeRest_noV3,
    apply.grantRest_noV3]

/-- `Apply`'s ids at `v3 = false`: unchanged. -/
theorem idsA_false (rq : apply.IRRModel) (out : apply.ApplyOut) (L : List w64) :
    apply.revokeIdsA rq false out (apply.grantIdsA rq false out L) = L ∧
      apply.grantIdsA rq false out L = L := by
  cases out <;> simp [apply.revokeIdsA, apply.grantIdsA, apply.revokeIds_noV3, apply.grantIds_noV3]

/-- A request's v2-only step is the entry's (`restEntryV2`). -/
theorem restEntryV2_req (m : EntryModel) (rq : apply.IRRModel) (r : apply.RestM)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq) :
    restEntryV2 m r = apply.restAfter rq false r := by
  unfold restEntryV2; rw [if_pos ht, if_neg hd, hdec]

/-- An entry with no data: nothing. -/
theorem restEntryV2_nodata (m : EntryModel) (r : apply.RestM) (ht : m.typ = W32 0)
    (hd : m.data = []) : restEntryV2 m r = r := by
  unfold restEntryV2; rw [if_pos ht, if_pos hd]

/-- (auth-lease S4 item 7b) A backend outcome of a request that is neither a KV write nor a revocation keeps the log. -/
theorem backendStep_keep (rq : apply.IRRModel) (log : mvcc.Log) (oc : apply.Outcome)
    (hkv : apply.isKVKind (apply.dispatchKind rq) = false) (hr : apply.dispatchKind rq ≠ .leaseRevoke)
    (hb : apply.backendStep rq log oc) : oc.logAfter log = log := by
  revert hb
  unfold apply.backendStep
  cases hd : apply.dispatchKind rq <;> intro hb <;> rw [hd] at hkv hr <;> simp only [apply.isKVKind] at hkv <;>
    first
    | exact absurd hkv (by decide)
    | exact absurd rfl hr
    | exact hb.elim
    | (subst hb; rfl)
    | (rcases hb with rfl | rfl <;> rfl)

/-- (auth-lease S4 item 7b) **Past the auth layer, every backend outcome is one the verdict admits**: the latest-state
verdict `kvOutL` at an outcome other than the auth layer's rejection passed every check, so it admits each outcome of
the inner chain. -/
theorem kvOutL_of_pass (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : apply.Chain)
    (rq : apply.IRRModel) (log : mvcc.Log) (oc oc' : apply.Outcome) (h : apply.kvOutL M hs ai ci rq log oc)
    (hne : oc ≠ .rejected .auth) (hb : apply.chainStep apply.backendStep ci rq log oc') :
    apply.kvOutL M hs ai ci rq log oc' := by
  unfold apply.kvOutL at h ⊢
  generalize apply.dispatchKind rq = k at h ⊢
  cases k <;> simp only at h ⊢ <;> try exact h.elim
  · obtain ⟨o, ho, e, he, h⟩ := h
    refine ⟨o, ho, e, he, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨-, hp⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨hb, hp⟩
  · obtain ⟨o, ho, h⟩ := h
    refine ⟨o, ho, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨-, hp⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨hb, hp⟩
  · obtain ⟨o, ho, e, he, h⟩ := h
    refine ⟨o, ho, e, he, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨-, hp⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨hb, hp⟩
  · obtain ⟨o, ho, h⟩ := h
    refine ⟨o, ho, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨-, hp⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨hb, hp⟩
  · obtain ⟨o, ho, h⟩ := h
    refine ⟨o, ho, ?_⟩
    rcases h with ⟨rfl, -⟩ | ⟨-, hp⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨hb, hp⟩

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

-- The tactic macros come before the proofs: a `macro` command waits for every proof above it
-- in the file (it compiles its expansion), so one placed between two proofs serializes them.

set_option hygiene false in
/-- The deferred update after an entry processed with no writes (state `{st with p := i}`):
`ci` is below `i`, so it is advanced to `i`; then the postcondition. -/
local macro "tail_skip" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt { st with p := m.index } Hp
      (srvLink γr.raft.raft ρ.lw) (lkMoveK_srvLink γ γr.raft.raft ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_true hce]
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  wp_apply hGT e m
  · iexact He
  (try wp_auto)
  obtain ⟨hlp, hle, hlpend⟩ := stLoaded_fields γ { st with p := m.index }
  wp_apply_core (wp_ci_advanceOpt (qo := qo) (Rw := TRow.triv) hS _ γ ci (stLoaded γ { st with p := m.index }) m.index m.term rt
      (by rw [hlpend]; exact Hp) (by rw [hlp]; exact Int.le_refl _)
      (by rw [ciEff_stLoaded]; exact hce) (srvLink γr.raft.raft ρ.lw)
      (lkStep_srvLink_advance γ γr.raft.raft ρ.lw _ _)) $$ [Hst Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hrtm
    iright; imodintro; iapply (hCIK.2 _ _ _ _ _ _); iexact HcpT
  iintro Hst Hrtm
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (try iframe Htok)
  iexists st.eff
  have hfin : { stLoaded γ { st with p := m.index } with k := m.index } =
      ({ k := m.index, p := m.index, eff := st.eff, pending := false } : ApplyState) := by
    unfold stLoaded; split <;> simp [Hp]
  rw [hfin] at *
  iexact Hst))

set_option hygiene false in
/-- The deferred update after an entry whose writes went through the hook (state
`⟨i, i, i, false⟩`): `ci` is `i`, nothing to do; then the postcondition. -/
local macro "tail_done" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt ⟨m.index, m.index, m.index, false⟩ rfl
      (srvLink γr.raft.raft ρ.lw) (lkMoveK_srvLink γ γr.raft.raft ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; intro h; exact absurd h hi0
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_false (by unfold ciEff; rw [ite_eq_right hi0]; exact Int.lt_irrefl _)]
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (try iframe Htok)
  iexists m.index
  have hfin : stLoaded γ ⟨m.index, m.index, m.index, false⟩ =
      ({ k := m.index, p := m.index, eff := m.index, pending := false } : ApplyState) := by
    unfold stLoaded; rw [ite_eq_right hi0]
  rw [hfin] at *
  iexact Hst))

set_option hygiene false in
/-- `Trigger(id, ar)`'s premise: every expectation registered under the entry's id is the
proposer's `resultΨ` of the entry's request (the claims agree), which the result meets. -/
local macro "trig" : tactic => `(tactic| (
  iright; iright
  iunfold waitTrig
  iintro %Ψ HR
  iunfold reqWaitR at HR
  icases HR with ⟨%d', %rq', %γf', %F', #Hcl', #Hfl', %Hp'⟩
  obtain ⟨hd', hΨ, -⟩ := Hp'
  subst hΨ
  -- (R2c) a waiter's claim is the incarnation's: the entry's claim is of its key
  ihave %Hdd := idClaim_agree_entry ρ.ids id d' m.data γf' γf kid0 $$ Hcl' Hcl0
  obtain ⟨Hdd, Hγ, hpx⟩ := Hdd
  replace hpx := hpx.symm
  subst Hdd Hγ
  -- (D21e (A)) a registered id is of the member's prefix: the floor its claim recorded
  ihave #HfF := HfFo $$ %hpx
  ihave %HFF := floorAt_agree γf' F' F $$ Hfl' HfF
  subst HFF
  rw [hdec] at hd'
  cases hd'
  iunfold resultΨ
  iexists ar, x.log, (kvClaim γr.kv (γr.raft.pre ++ A))
  isplitr
  · ipureintro; rfl
  isplitl [HTr]
  · iexact HTr
  isplitl
  rotate_left
  · iexact HeW
  iunfold resultIsW
  isplitr
  · ipureintro; exact Har0
  iexists x, x', out
  iframe HRes Hcert HMint Hcx' Hrcx' HGA
  isplitr
  · ipureintro
    first
      | exact ⟨Hstep0.1, Hstep0.2, rfl, Hwvf hpx⟩
      | exact ⟨apply.applyStepCl_of (by assumption) Hstep0.1, Hstep0.2, rfl, Hwvf hpx⟩
  isplitr
  · ipureintro; exact HaOn
  isplitl [Hcm HLpre Hmono]
  · iunfold appliedWit
    iexists m.index
    rw [Hrd]
    iframe Hcm HLpre Hmono
    iapply boot_lt_index_inv γr.raft A m Htyp hiA
    iframe HrIg HAm
  isplitr
  · ipureintro; exact Hwfl
  iexists _; iexact HVA))

set_option hygiene false in
/-- The deferred update in either state. -/
local macro "tail_any" : tactic => `(tactic| (
  rcases hst1 with rfl | rfl
  · tail_done
  · tail_skip))

set_option hygiene false in
/-- The uber-applier's row put back (`srvApplyKVOn`) at the names of the call. -/
local macro "repack" : tactic => `(tactic| (
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Happl
  isplitl [HKV]
  · iexact HKV
  isplitl [Hbo]
  · iexact Hbo
  isplitl [HRA]
  · iexact HRA
  isplitl [HAR]
  · iexact HAR
  isplitr [Hrdat]
  · iexists fv.w, RD
    iframe Hw Hwok' HRD
  iexact Hrdat))

/-- (2026-12-14) An admitted admin request is not a lease-primary one. -/
theorem adminKindOk_nonLP (rq : apply.IRRModel) (h : apply.adminKindOk rq) :
    apply.dispatchKind rq ≠ .leasePrimary := by
  intro hk; unfold apply.adminKindOk at h; rw [hk] at h; first | exact h | simp at h

/-- (2026-12-14) A request of `kvCover` is not a lease-primary one. -/
theorem kvCover_nonLP (rq : apply.IRRModel) (h : kvCover rq) : apply.dispatchKind rq ≠ .leasePrimary := by
  intro hk; unfold kvCover at h; rw [hk] at h; first | exact h | simp at h

set_option hygiene false in
/-- The hook's triple and the closing of `Q` (the premise `apply.Apply`'s triples take with `v3`), at the caller's
verdict `X` (Finding 11's F11-a): the hook's triple with the unbumped witness framed, the close at the server's channel
(`hookClose_srv`), whose identity case takes `hid` (the entry's KV step the identity, from the outcome fact at the log
kept). -/
local macro "hook_pre" X:term:max hid:term:max bl:term:max hbl:term:max hnl:term:max : tactic => `(tactic| (
  -- (2026-12-14, #92 7705547907) not a lease-primary entry: it leaves the claim (`hclE`)
  have hnlP : apply.dispatchKind rq ≠ .leasePrimary := $hnl
  have hclE : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; exact hnlP)
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod srvNxT_entryOpt qo γ st γr ρ.lw E A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave Hhk := bkToks_srv (hloan := apply.cmpLoanRev_plain true _ _ rfl) (BLf := $bl) (hnl := fun _ => hnlP) (cl := kvClaim γr.kv A) (Ch := srvApi.srvChan γ ρ.lw) (c := x.chain) (rq := rq) (log := x.log) true E dB Hd
    (srvIds E (appliedTableM γr A).ids) $X
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [Hwt Hrt]
  · iframe Hwt Hrt
    simp only [↓reduceIte]
    isplitr
    · -- (I-R; D67 layer 4b, lead 9) the hook's run at the names' mode (`hookSpec_run`): at `γ.rd = true` the batch lock
      -- holder's read lent at the server's backend `dB` (`srvBeHooked`'s pins, the tie `srvBeTie`)
      ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
      · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
      iunfold srvBeHooked at HbhB
      icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
      obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
      have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
      subst Bh
      rw [HEP]
      iapply (hookAt_runOptNZ (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) ($bl dB) HEnn
        (fun _ => ⟨hbn, hbP, hbt dB Hd⟩) $hbl)
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · rw [HEP]
      iapply (hookClose_srvOpt qo γ TM γr ρ.lw E A m st ci b rt hiA hpre $hid hclE) $$ Hinv Hlp HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

set_option hygiene false in
/-- (2026-12-14, #92 7705547907) `hook_pre` at a lease-primary entry (`hl`): the tokens with the lease-primary close
(`bkToks_srvLP`), at the claim `kvClaim γr.kv A` the thread holds, closed by `lpCl_link` at the server's link. -/
local macro "hook_preLP" X:term:max bl:term:max hbl:term:max : tactic => `(tactic| (
  have hcSL : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A + W64 1 :=
    kvClaim_snoc_LP γr.kv A m rq Htyp hdata hv hdec hl.1
  have hnwL : kvClaim γr.kv A + W64 1 ≠ kvClaim γr.kv A := by
    intro h; have h2 : uint.Z (kvClaim γr.kv A + W64 1) = uint.Z (kvClaim γr.kv A) := by rw [h]
    word
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod srvNxT_entryOpt qo γ st γr ρ.lw E A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
  · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
  iunfold srvBeHooked at HbhB
  icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
  obtain ⟨HtieB, hKB, -, hPkB, -, -, hγckB, -, hbn, hbP, -⟩ := Hbhp
  have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
  subst Bh
  have hTMe : batchLockInv (GF := GF) γ TM =
      batchLockInv γ (TMsc γr.raft.raft.cl γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True))) :=
    (congrFun HEP dB).symm.trans hPkB
  ihave Hhk := bkToks_srvLP (BLf := $bl) (hl := hl.1) (Ch := srvApi.srvChan γ ρ.lw) (c := x.chain) (rq := rq) (log := x.log)
    (cl := kvClaim γr.kv A) true E dB Hd
    (srvIds E (appliedTableM γr A).ids) $X
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [Hwt Hrt]
  · iframe Hwt Hrt
    simp only [↓reduceIte]
    isplitr
    · rw [HEP]
      iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) ($bl dB) HEnn
        (fun hr => ⟨hbn, hbP, hbt dB Hd, $hbl hr⟩))
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · rw [HEP, hγckB]
      iapply (lpCl_link qo γ TM (srvLink γr.raft.raft ρ.lw) ρ.lw m st ci b rt dB (TMsc γr.raft.raft.cl) iprop(True) (hTMc γr.raft.raft.cl) (kvClaim γr.kv A) hTMe hKB
        iprop(inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft ρ.lw)) ∗ srvLatePub ρ.lw γr E ∗
          srvRLogLb γr.raft (A ++ [m]))
        (by iintro ⟨#H, -, -⟩; iexact H)
        (lpPut_srvOpt qo γ γr ρ.lw E A m st (kvClaim γr.kv A) (by have h1 := hpre.2.1; have h2 := hpre.2.2.1; have h3 := hiA; rw [h1] at h2 h3; word) hcSL hnwL)
        (lpClose_frameRow (lpClose_srvOpt qo γ γr ρ.lw E A m st (kvClaim γr.kv A) hiA hpre (hidE (by rw [hkeepM])) hcSL)))
      isplitr
      · imodintro; itrivial
      iframe Hinv Hlp HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

set_option hygiene false in
/-- (2026-12-14) `hook_preLP` at the generic link (`hook_preG`'s `nops`, `links`, `prs`). -/
local macro "hook_preGLP" X:term:max bl:term:max hbl:term:max : tactic => `(tactic| (
  have hcSL : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A + W64 1 :=
    kvClaim_snoc_LP γr.kv A m rq Htyp hdata hv hdec hl.1
  have hnwL : kvClaim γr.kv A + W64 1 ≠ kvClaim γr.kv A := by
    intro h; have h2 : uint.Z (kvClaim γr.kv A + W64 1) = uint.Z (kvClaim γr.kv A) := by rw [h]
    word
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
  · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
  iunfold srvBeHooked at HbhB
  icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
  obtain ⟨HtieB, hKB, -, hPkB, -, -, hγckB, -, hbn, hbP, -⟩ := Hbhp
  have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
  subst Bh
  have hTMe : batchLockInv (GF := GF) γ TM =
      batchLockInv γ (TMsc γr.raft.raft.cl γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True))) :=
    (congrFun HEP dB).symm.trans hPkB
  ihave Hhk := bkToks_srvLP (BLf := $bl) (hl := hl.1) (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) (c := x.chain) (rq := rq) (log := x.log)
    (cl := kvClaim γr.kv A) true E dB Hd
    (srvIds E (appliedTableM γr A).ids) $X
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ primaryTicket tk s γ E γr m.index) $$ [Hwt Hrt HTicket]
  · iframe Hwt Hrt
    simp only [↓reduceIte]
    isplitr
    · rw [HEP]
      iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) ($bl dB) HEnn
        (fun hr => ⟨hbn, hbP, hbt dB Hd, $hbl hr⟩))
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · rw [HEP, hγckB]
      iapply lpCl_frame
      isplitl [HTicket]
      · iexact HTicket
      iapply (lpCl_link qo γ TM (links γr k0 ρ.lw) ρ.lw m st ci b rt dB (TMsc γr.raft.raft.cl) claimGuard (hTMc γr.raft.raft.cl) (kvClaim γr.kv A) hTMe hKB
        iprop(inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 ρ.lw)) ∗ srvLatePub ρ.lw γr E ∗
          srvRLogLb γr.raft (A ++ [m]))
        (by iintro ⟨#H, -, -⟩; iexact H)
        (nops.lpPut γ γr ρ.lw E k0 A m st (kvClaim γr.kv A) (by have h1 := hpre.2.1; have h2 := hpre.2.2.1; have h3 := hiA; rw [h1] at h2 h3; word) hcSL hnwL)
        (nops.lpClose γ γr ρ.lw E k0 A m st (kvClaim γr.kv A) hiA hpre HKr (hidE (by rw [hkeepM])) hcSL
          TM (fun _ => skip_crev_nonCmp γr.kv A m rq hdec (by rw [hl.1]; decide)) hRow))
      isplitr
      · iapply (hguard γr.raft.raft.cl m.index m.term rt); iexact HcpT
      iframe Hinv Hlp HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

set_option hygiene false in
/-- `hook_pre` without the entry's target witness `HnxE` (the claim-skipped revocation's arm: no commit, the KV model kept). -/
local macro "hook_pre_nonx" MC:term:max X:term:max hid:term:max bl:term:max hbl:term:max hnl:term:max : tactic => `(tactic| (
  -- (2026-12-14, #92 7705547907) not a lease-primary entry: it leaves the claim (`hclE`)
  have hnlP : apply.dispatchKind rq ≠ .leasePrimary := $hnl
  have hclE : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; exact hnlP)
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave Hhk := bkToks_srv (hloan := apply.cmpLoanRev_other true _ rq (by rw [hk]; decide)) (BLf := $bl) (hnl := fun _ => hnlP) (cl := kvClaim γr.kv A) (Ch := $MC) (c := x.chain) (rq := rq) (log := x.log) true E dB Hd
    (srvIds E (appliedTableM γr A).ids) $X
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [Hwt Hrt]
  · iframe Hwt Hrt
    simp only [↓reduceIte]
    isplitr
    · -- (I-R; D67 layer 4b, lead 9) the hook's run at the names' mode (`hookSpec_run`): at `γ.rd = true` the batch lock
      -- holder's read lent at the server's backend `dB` (`srvBeHooked`'s pins, the tie `srvBeTie`)
      ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
      · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
      iunfold srvBeHooked at HbhB
      icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
      obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
      have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
      subst Bh
      rw [HEP]
      iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) ($bl dB) HEnn
        (fun hr => ⟨hbn, hbP, hbt dB Hd, $hbl hr⟩))
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · rw [HEP]
      iapply (nops.close γ TM γr ρ.lw E k0 A m st ci b rt hiA hpre hpreE hrs $hid hclE
        (fun _ => skip_crev_nonCmp γr.kv A m rq hdec (by rw [hk]; decide)) hRow) $$ Hinv Hlp HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

/-- The backend sees the applied table before this entry. When lease tracking is
disabled it sees no ids, so its success branch still implies membership. -/
private theorem opArM_applied (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (S : AlarmSet) (ar : Loc) (rq : apply.IRRModel) (out : apply.ApplyOut) (hp : γr.raft.pre = []) :
    opArM E (srvIds E (appliedTableM γr A).ids) S ar rq out ⊢
      opArM E (kvLeases γr.kv A).ids S ar rq out := by
  have hs : ∀ id, id ∈ srvIds E (appliedTableM γr A).ids → id ∈ (kvLeases γr.kv A).ids := by
    unfold srvIds appliedTableM
    split <;> simp [hp]
  unfold opArM
  split
  · split
    · iintro ⟨%v, #Hv, Hr⟩
      iexists v; iframe Hv
      icases Hr with (Hr | Hskip)
      · ileft
        iunfold apply.revokeAnswer at Hr
        iunfold apply.revokeAnswer
        split
        · icases Hr with ⟨%r, %he, Hr⟩
          iexists r
          isplitr
          · ipureintro; exact he
          icases Hr with (⟨%hok, Hresp⟩ | Herr)
          · ileft; iframe Hresp
            ipureintro; exact ⟨hok.1, hs _ hok.2⟩
          iright; iexact Herr
        itrivial
      iright; iexact Hskip
    iintro H; iexact H
  iintro; itrivial

set_option hygiene false in
/-- `Trigger(id, ar)`'s premise in the mode `on`: every expectation registered under the entry's
id is the proposer's `resultΨOn` of the entry's request, which the result meets. -/
local macro "trig_on" : tactic => `(tactic| (
  iright; iright
  iunfold waitTrig
  iintro %Ψ HR
  iunfold reqWaitRM at HR
  icases HR with ⟨%d', %rq', %γf', %F', #Hcl', #Hfl', %Hp'⟩
  obtain ⟨hd', hΨ, -⟩ := Hp'
  subst hΨ
  -- (R2c) a waiter's claim is the incarnation's: the entry's claim is of its key
  ihave %Hdd := idClaim_agree_entry ρ.ids id d' m.data γf' γf kid0 $$ Hcl' Hcl0
  obtain ⟨Hdd, Hγ, hpx⟩ := Hdd
  replace hpx := hpx.symm
  subst Hdd Hγ
  ihave #HfF := HfFo $$ %hpx
  ihave %HFF := floorAt_agree γf' F' F $$ Hfl' HfF
  subst HFF
  rw [hdec] at hd'
  cases hd'
  rw [resultΨM_true]
  iunfold resultΨOn
  iexists ar, x.log, sa, (kvLeases γr.kv A), (kvAlarms γr.kv.c0 A), (kvClaim γr.kv A)
  isplitr
  · ipureintro; rfl
  isplitl [HTr]
  · iexact HTr
  isplitl
  rotate_left
  · iexact HeW
  iunfold resultIsWOn
  isplitr
  · ipureintro; exact Har0
  iexists x, x', out
  first
    | iframe HVA
    | ihave HVA := opArM_applied E γr A _ ar rq out hpreE $$ HVA
      iframe HVA
  iframe HRes Hcert HMint Hcx' Hrcx' HGA
  isplitr
  · ipureintro
    first
      | exact ⟨Hstep0.1, Hstep0.2, rfl, Hwvf hpx, Htie, HnsT⟩
      | exact ⟨apply.applyStepCl_of (by assumption) Hstep0.1, Hstep0.2, rfl, Hwvf hpx, Htie, HnsT⟩
  isplitr
  · ipureintro; exact HaOn
  isplitr [HAu]; rotate_left
  · isplitr
    · iexact HtA
    isplitr
    · iexact HpR
    isplitr
    · iexact HqA
    iframe HAu
    ipureintro; exact Hwfl
  iunfold appliedWit
  iexists m.index
  rw [Hrd]
  iframe Hcm HLpre Hmono
  iapply boot_lt_index_inv γr.raft A m Htyp hiA
  iframe HrIg HAm))

set_option hygiene false in
/-- **`applyEntryNormal`'s test for triggering the waiter at once** (`server.go:2048`): some boolean `bNS`
(`wp_noSpace_cond`), the rest resource read and given back. `ns_run` goes on. -/
macro "ns_test" ch:term:max : tactic => `(tactic| (
  ihave #Hast : isAlarmStore fv.alarmStore CorruptionCheck.noSpaceOnly $$ []
  · icases Halm with ⟨#Hast, -⟩; iexact Hast
  icases HKV with ⟨%xK, %outK, %saK, HK1, %HK2, HK3, HK4, HK5, HRS⟩
  (try wp_auto)
  wp_apply (wp_noSpace_cond hIs hAG s _ fv.alarmStore E γr k0 (A ++ [m]) CorruptionCheck.noSpaceOnly err ens Hensp)
    $$ [s HRS] as %bNS ⟨s, HRS⟩
  · iframe HerrIs Hens Hast Hsite Has s HRS
  ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
      srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) $ch ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
      entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
      $$ [HK1 HK3 HK4 HK5 HRS]
  · iexists xK, outK, saK
    iframe HK1 HK3 HK4 HK5 HRS
    ipureintro; exact HK2))

set_option hygiene false in
/-- **The waiter triggered, at once or by the goroutine that raises the alarm** (`server.go:2048-2071`), then the tail
`tl` (the deferred update and the postcondition). `HP`: `Trigger`'s premise for the entry's result (`trigPre`); `HT`: its
triple. At `bNS` true the apply thread triggers. At `bNS` false it logs, and hands `HP` to a goroutine (`GoAttach`, on the
apply loop's `wgMu` slot and thread token, `srvGoResLp`), which proposes `ACTIVATE` of `NOSPACE` (`srvAlarmRaiseOk`),
drops the answer, and triggers. -/
macro "ns_run" tl:tactic : tactic => `(tactic| (
  cases bNS
  rotate_left
  · (try wp_auto)
    rw [Hwi]
    (try wp_auto)
    (try dsimp only)
    iunfold trigPre at HP
    wp_apply HT $$ HP
    (try wp_auto)
    $tl
  · (try wp_auto)
    iunfold srvGoResLp at Hgr
    icases Hgr with ⟨HgoR, HbmR, #HcfR, #HraR⟩
    ihave #HraS := HraR
    iunfold srvAlarmRaiseOk at HraS
    icases HraS with ⟨%sctx, %rmid, #Hsctx, #Hsmid, #HraT⟩
    ihave #PzapR : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #PhumR : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    wp_apply hLg s fv.lg $$ [Hlr] as ⟨-, Hlr⟩
    · iframe #; iframe Hlr
    (try wp_auto)
    wp_apply hZI as %fR0 -
    wp_apply hHB as %hbR -
    wp_apply hZS as %fR1 -
    wp_apply hZE as %fR2 -
    wp_apply (wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [fR0, fR1, fR2])
    isplitr
    · ipureintro; rfl
    iintro %fslR ⟨-, -⟩
    wp_auto
    ipersist s
    ipersist id
    ipersist ar
    wp_apply hW fv.lg _ _ $$ []
    · iframe #
    (try wp_auto)
    icases srvGoRes_open s $$ HgoR with ⟨%γgR, HgoR⟩
    wp_apply wp_GoAttach_tokT hGA s γgR _ (trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)) $$ [HgoR HP] as HgoR
    · iframe HgoR HP
      iintro !> %ΦR ⟨HP, HrunR, HtkR⟩ HΦR
      wp_auto_lc 1
      wp_apply hMID s rmid $$ []
      · iframe #
      (try wp_auto)
      iapply fupd_wp
      imod alarmReq_freeze_lit _ _ ⊤ $$ [«$r0»] with #HrF
      · iframe «$r0»; ipureintro; rfl
      imodintro
      (try wp_auto)
      ihave Hirr := irrReqOwn_lit «$a1_ptr» { EtcdPb.irrEmpty with alarm := some (raiseReqC rmid) } _
        (irrAlarm ⟨W32 1, W32 1, rmid⟩)
        (irrRepr_of_none rfl rfl rfl rfl rfl rfl) rfl (by irr_size (raiseReqC_size rmid)) $$ [«$a1»]
      · iframe «$a1»
        isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        simp only [EtcdPb.irrOptsRo, EtcdPb.irrEmpty, EtcdPb.optRo]
        repeat (isplitr; · first | (ipureintro; trivial) | (iExactEq HrF; rfl))
        first | (ipureintro; trivial) | (iExactEq HrF; rfl)
      wp_apply HraT $$ [Hlc1 Hirr HtkR] as %respR %errR HtkR
      · iframe Hlc1 Hirr HtkR
      (try wp_auto)
      rw [Hwi]
      (try wp_auto)
      (try dsimp only)
      iunfold trigPre at HP
      wp_apply HT $$ HP
      (try wp_auto)
      iapply HΦR
      iframe HrunR HtkR
    (try wp_auto)
    ihave HgoR := srvGoResAt_close s γgR $$ HgoR
    ihave Hgr : srvGoResLp s ρ.kv E $$ [HgoR HbmR]
    · iunfold srvGoResLp; iframe HgoR HbmR HcfR HraR
    $tl))

set_option hygiene false in
/-- **What the applied log's alarm set says of the apply thread's chain and of the entry** (#89): after the model's step
(`Hxch`, `Hch0`) and `hpreE`. -/
macro "cap_facts" : tactic => `(tactic| (
  imod kv_log_plain_on γr.raft γr.kv (A ++ [m]) $$ HkIg HrIg HAm with %HpcA
  have HnsO : ∀ p ∈ kvAlarms γr.kv.c0 A, p.2 = alarmTyNoSpace :=
    kvAlarms_noSpaceOnlyOn (lm := γr.kv.lm) γr.kv.c0 (fun e he => HpcA.1 e (List.mem_append_left _ he))
  have HxchC : x.chain = apply.alarmChain true (nsAt γr.kv A) false := applied_chain_cap γr.kv A x.chain Hch0 Hxch
  have HxchP : x.chain = kvChainAt γr.kv (γr.raft.pre ++ A) := by rw [hpreE, List.nil_append]; exact Hxch
  have Hchd : x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn) :=
    applied_chain_or γr.kv A x.chain E.authOn hAuthOn HxchC
  have HchNA : ∀ rq, apply.irrDecode m.data = some rq → apply.dispatchKind rq ≠ .alarm →
      kvChainAt γr.kv (A ++ [m]) = kvChainAt γr.kv A := fun rq hd hk =>
    kvChainAt_snoc_noAlarm γr.kv A m (fun _ _ rq' h => by rw [hd] at h; cases h; exact hk)))

set_option hygiene false in
/-- An entry's application above the start (`v3` true) to the postcondition: the deferred update,
the result handed to the waiter (`ns_run`: at once, or by the goroutine that raises the alarm), at the call's names: the step
and floor (`Hstep0`), the auth layer's verdict tied (`Htie`), the model's state after it
(`hmod`, `hc'`) at the table `lt'`, the auth row at `sa'` (`HAR`), the rest buckets one entry later (`HRS`). -/
local macro "tail_on" sa':term:max lt':term:max hidS:term:max : tactic => `(tactic| (
  ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      unbumpWit ρ.lw ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout]
  · ihave Hout := cPost_true_cases _ _ _ $$ Hout
    icases Hout with (⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩ | ⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩, %Hne⟩)
    · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; left; rfl
    · imod skip_done_srvOpt qo γ st m.index γr ρ.lw E A m Hp hi hlt hiA.symm $hidS
        (by first | exact hclE | exact (kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; exact Hne.1)))
        $$ Hinv Hlp HAm Hst with Hst
      imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; right; rfl
  imod Hj with ⟨%st1, Hst, Happ, Hrtm, Hbe, Hlh, Hub, %hst1⟩
  ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
  ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
  ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub Hq
  iunfold apply.applyTok at Htt
  irename Htt => Hmr
  imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, #Hcert, #Hcx', #Hrcx', %Hwf'⟩
  have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
  have Hwfl : mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63 := by
    obtain ⟨_, hr, h⟩ := Hwf'; exact ⟨(mvcc.api.reach_logWf _ hr).1, h⟩
  imod revAuth_step E x.log x'.log (applyStep_grow Hstep0.1) Hlen ⊤ $$ HRA with ⟨HRA, HMint⟩
  ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) ($sa', x'.log, $lt') $$ [Hka]
  · rw [hmod]; iexact Hka
  ihave ⟨Hka, -, %Hafter⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
  ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x' $sa' _ m.index hiA (by first | exact HcNext | exact hc'.trans (Hxch.trans HchA.symm))
    (crevOf_applyStepOn γr.kv A m rq true x x' out (fun hk => plainEntryOn_cmpOk Hpe Htyp hdata rq hdec hk)
      Htyp hdata hdec (decide_eq_true hv) Hstep0.1 Hxch Hxcr) $$ Hka
  -- (E3t) the auth state after the entry published, for the waiter
  imod srvAuthApplyResB_publish s ua E γa $sa' hM $$ Hb HAR with ⟨HAR, #HpA⟩
  ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
  · iunfold srvRestM
    rw [srvClaimM_snoc_req γr A m rq Htyp hdata hdec hv, srvClaimM_true]
    iframe HRS Hclh Htag
  icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
  · iframe HRS HAm
  imod applied_predepositM s E γr v m.index x.log x'.log Hvi
    (applyStep_prefix rq true x x' out Hstep0.1) (srvClaimM γr (A ++ [m])) $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
  ihave HRS := HRSw $$ Hcq
  imod srvApplyKVW_leasePublished E γr (A ++ [m]) hpreE $$ [HKV HRS HAm] with ⟨HKV, HRS, #HleasePub⟩
  · iframe HKV HRS HAm
  icases srvAppliedPre_log γr v m.index x'.log $$ Hpre with ⟨Hpre, #HLpre⟩
  ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
      srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
      entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
      $$ [HKV Hua Hbo HRD HRA HAR Hrdat Hpre Hka HRS]
  · iexists x', out, $sa'
    iframe Hpre Hka HRS
    isplitl
    · repack
    isplitr
    · ipureintro; unfold entryStep; rw [ite_eq_right hdata]
      exact ⟨rq, id0, hdec, hid, apply.applyStepCl_of HnSk Hstep0.1⟩
    iunfold entryDelivered
    icases Hdel with (%Hwv | #Hg)
    · ileft; ipureintro; right; exact Hwv
    · iright; iexists rq, id0; iframe Hg; ipureintro; exact ⟨hdec, hid⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    tail_any
  iunfold apply.resultErrOk at Har
  icases Har with (%Hnull | ⟨%err, #Herr, #HerrIs⟩)
  · exact absurd Hnull Hif
  have Har0 : ar ≠ null := Hif
  ihave HGA := HGA0 $$ %Har0
  ihave HVA := HVA0 $$ %Har0
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perrs
  icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
  have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
    noSpaceTie_of_step _ rq x x' out HxchC Hstep0.1
  ns_test (srvApi.srvChan γ ρ.lw)
  iunfold waitInvM at Hwok
  icases Hwok with ⟨⟨%RD0, Hwok⟩, #Hwn⟩
  iunfold isWait at Hwok
  icases Hwok with ⟨%wi, %Hwi, -, #HTrig, -⟩
  subst Hid
  -- the entry at its position after the applied raft log `A`, whose mode-`on` model is the
  -- auth state and the log the entry met
  ihave #Hcl0a : idClaimAny ρ.ids id m.data γf $$ []
  · iunfold idClaimAny; iexists kid0; iexact Hcl0
  ihave #HeW : iprop(entryWitOn E ρ rq x.log sa (kvLeases γr.kv A) (kvAlarms γr.kv.c0 A) (kvClaim γr.kv A)) $$ []
  · iunfold entryWitOn
    iexists A ++ [m], A.length, m, id, γf
    simp only [ReqNames.raft, ReqNames.kv, Hrd]
    iframe HAm Hcl0a
    isplitr
    · ipureintro
      refine ⟨by simp, Htyp, hdec, hid, ?_, by rw [List.take_left' rfl], by rw [List.take_left' rfl]; simp [reqClaim, ReqNames.kv, ReqNames.raft, Hrd]⟩
      rw [List.take_left' rfl, ← Hxl]
    have htk : (A ++ [m]).take (A.length + 1) = A ++ [m] := List.take_of_length_le (by simp)
    rw [htk]; iframe HleasePub
    isplitl
    · rw [← Hafter]
      iexact HpA
    unfold kvModel; rw [← Hafter]; iexact Hcert
  ihave #HT := HTrig $$ %id %(interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)
  ihave %Hot := entryRegd_none_key ρ.wait ρ.ids m ot rq id γf kid0 ⟨hdec, hid⟩ $$ Hreg Hcl0
  -- `Trigger`'s premise for the result, whoever triggers (#89 piece F)
  ihave HP : trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar) $$ [Hdel HRes HTr HMint HAu HGA HVA]
  · iunfold trigPre
    icases Hdel with (%Hwv | #Hg)
    · have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun _ => Hwv
      trig_on
    · cases ot with
      | some t => ileft; iexists t; iunfold waitGoneOpt at Hg; iexact Hg
      | none =>
        have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun h => absurd h (Hot rfl hdata)
        trig_on
  ns_run tail_any))

set_option hygiene false in
/-- The uber-applier's row put back (`srvApplyKVOn`), as `EtcdServer__applyEntryNormal.lean`'s. -/
local macro "repackR" : tactic => `(tactic| (
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Happl
  isplitl [HKV]
  · iexact HKV
  isplitl [Hbo]
  · iexact Hbo
  isplitl [HRA]
  · iexact HRA
  isplitl [HAR]
  · iexact HAR
  isplitr [Hrdat]
  · iexists fv.w, RD; iframe Hw Hwok' HRD
  iexact Hrdat))

set_option hygiene false in
/-- After `apply.Apply`: the KV row's certificate, its revision authority, the return. -/
local macro "tailR" : tactic => `(tactic| (
  ihave HFS : srvFS s $$ [HFS]
  · rw [← HEo.1]; iexact HFS
  imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, -, -, -, %Hwf'⟩
  have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
  imod revAuth_step E x.log x'.log (applyStep_grow Hstep) Hlen ⊤ $$ HRA with ⟨HRA, -⟩
  (try wp_auto)
  imodintro
  first | iapply HΦ | (wp_pures; iapply HΦ)
  iframe Hbe Hrtm Hst Hlr Hgr Hmr HFS HRS
  iexists x', out
  isplitl
  · repackR
  ipureintro; unfold entryStep; rw [ite_eq_right hdata]
  exact ⟨rq, id0, hdec, hid, apply.applyStepCl_of apply.not_claimSkips_false Hstep⟩))

theorem ciEff_stLoaded (γ : ApplyNames) (st : ApplyState) :
    ciEff γ (stLoaded γ st).k = ciEff γ st.k := by
  unfold stLoaded; split <;> simp_all [ciEff]

theorem stLoaded_fields (γ : ApplyNames) (st : ApplyState) :
    (stLoaded γ st).p = st.p ∧ (stLoaded γ st).eff = st.eff ∧
      (stLoaded γ st).pending = st.pending := by
  unfold stLoaded; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **The writer facts of an applier state** (`srvApplyKV_writer`'s, at the apply thread's window, `srvApplyKVW`,
under the store invariant alone: for a state unpacked from `srvApplyKV`/`srvApplyKVOn`, after `apply.Apply`; strict
M1, in place of the sole writer's `applyKV_idxCert`). -/
theorem applyKV_writer [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (hw : envWitOk E) (ua : GoInterface) (x : apply.ApplyKV) :
    □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ⊢ srvApplyKVW E Ch ua x ={⊤}=∗
      srvApplyKVW E Ch ua x ∗ srvApi.kvLogLb E.γs x.log ∗ E.Nx x.log ∗ ⧖ (mvcc.logCh x.log) ∗
      ⌜∃ c, mvcc.api.MvccReachable (srvApi.stAt x.log c) ∧ x.log.length + 3 ≤ 2 ^ 63⌝ := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  iintro #Hs Hkv
  iunfold srvApplyKVW at Hkv
  icases Hkv with ⟨%wn, %Hwn, Hkv⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hp', Ho, Hk, Hc⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨⟨%c, Hw⟩, Hk⟩
  imod srvApi.writer_facts E.Nx E.Cp Hp Hr E.kv E.γ E.γs x.log c $$ Hs Hw with
    ⟨Hw, #Hlb, #Hnx, #Hrc, %Hre⟩
  imodintro
  iframe Hlb Hnx Hrc
  isplitl
  · iunfold srvApplyKVW
    iexists wn
    isplitr
    · ipureintro; exact Hwn
    iunfold apply.applyKV
    iexists p
    iframe Ho Hc
    isplitr
    · ipureintro; exact Hp'
    iunfold apply.kvOwn
    iframe Hk
    iexists c
    iframe Hw
  · ipureintro; exact ⟨c, Hre⟩

/-- The applier state at a window the server's environment allows (`srvApplyKVW`). -/
theorem srvApplyKVW_of (E : apply.AEnv GF) (wn : Option lease.LWin) (ua : GoInterface) (x : apply.ApplyKV)
    (h : E.lg = false → wn = none) :
    apply.applyKV { E with win := wn } Ch ua x ⊢ srvApplyKVW E Ch ua x := by
  iintro H
  iunfold srvApplyKVW
  iexists wn
  iframe H
  ipureintro; exact h

/-- **The entry's window** (auth-lease S4 item 7b): in a cluster that grants leases, the apply thread opens the window
of the entry, its target the items of the committed model log `Lt` after it (`srvApi.applyKV_push`); otherwise the
state as it is (no window). -/
theorem srvApplyKVW_push (Hp : mvcc.api.persistent.law (GF := GF)) (Hr : mvcc.api.mvccState_reachable.law (GF := GF))
    (E : apply.AEnv GF) (Fr : Prop) (hq : E.stq = (1 : Qp).half.half.half) (hw : envWitOk E)
    (ua : GoInterface) (x : apply.ApplyKV) (Lt : mvcc.Log) (hlt : x.log <+: Lt) :
    □ srvApi.kvStoreInvG (GF := GF) E.kv E.γ E.Nx E.Cp E.γs ∗ srvApi.winTieRes E Fr ∗
      (⌜E.lg = true⌝ → □ E.Nx Lt) ∗ srvApplyKVW E Ch ua x ={⊤}=∗
      ∃ wn : Option lease.LWin, ⌜(E.lg = false → wn = none) ∧
        (E.lg = true → ∃ s, wn = some (s, srvApi.itemsOfLog Lt))⌝ ∗ apply.applyKV { E with win := wn } Ch ua x := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  iintro ⟨#Hk, #Ht, Hnx, Ha⟩
  iunfold srvApplyKVW at Ha
  icases Ha with ⟨%w0, %Hw0, Ha⟩
  cases hlg : E.lg
  · imodintro
    iexists w0
    iframe Ha
    ipureintro; exact ⟨fun _ => Hw0 hlg, fun h => by cases h⟩
  · ihave #Hnx := Hnx $$ %rfl
    imod (srvApi.applyKV_push Hp Hr E Fr hq w0 ua x Lt hlt) $$ [Hk Ht Ha Hnx] with ⟨%s, Ha⟩
    · iframe Hk Ht Ha Hnx
    imodintro
    iexists some (s, srvApi.itemsOfLog Lt)
    iframe Ha
    ipureintro; exact ⟨fun h => absurd h (by decide), fun _ => ⟨s, rfl⟩⟩

/-- `winTgt` at the entry's window: every backend outcome lease-exact at `L` leaves the committed model log `Lt`. -/
theorem winTgt_of_log (wn : Option lease.LWin) (rq : apply.IRRModel) (log Lt : mvcc.Log) (L : List w64)
    (hw : ∀ s T, wn = some (s, T) → T = srvApi.itemsOfLog Lt)
    (h : ∀ oc, apply.backendStep rq log oc → apply.leaseExactL L rq log oc → oc.logAfter log = Lt) :
    apply.winTgt wn rq log L := by
  intro s T hs oc hb he
  rw [hw s T hs, h oc hb he]

/-- `kvAppliedLOn`'s raft witness in the mode `on` (`kvNxOn`), the state kept. -/
theorem kvAppliedLOn_nx (γ : ServerRaftNames) (γk : KVNames)
    (B : List EntryModel) (s : OnState)
    (hk : mvcc.LogPutsLe etcdKeyMax (kvModel γk B) ∧
      txn.NoDupKeysPerRev (kvModel γk B)) :
    kvAppliedLOn (GF := GF) γ γk B s ⊢ kvAppliedLOn γ γk B s ∗ kvNxOn γ γk s.2.1 := by
  iintro H
  iunfold kvAppliedLOn at H
  icases H with ⟨#HB, Hhi, #Hc, %Hl⟩
  isplitl
  · iunfold kvAppliedLOn; iframe HB Hhi Hc; ipureintro; exact Hl
  · iunfold kvNxOn; iexists B; iframe HB; ipureintro; rw [Hl]; exact ⟨rfl, hk⟩

/-- **The tokens `apply.Apply` takes, at the server's tie** (`apply.bkToks`): the write-back token
of the tie's backend `d` (`srvWT_at`), the apply thread's reader token of it (`srvBeOwn`'s), and,
with `v3`, the hook's run at `d`'s batch lock with the caller's update. -/
theorem bkToks_srv {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : apply.AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} (T : List w64) (X : apply.Outcome → Prop)
    (Pre Q Post : IProp GF) {cl : w64} (hnl : v3 = true → apply.dispatchKind rq ≠ .leasePrimary)
    (hloan : apply.cmpLoanRev v3 Ch rq = none) :
    apply.bkWT d ∗ apply.bkRT d ∗
      (if v3 then iprop(mvcc.api.hookRun (E.Pk d) E.f Pre Q (BLf d) ∗
        (Q -∗ ∃ x : Ch.X, Ch.I x ∗ (((Ch.I x ∗ ⌜apply.closeOk c rq log E.lg T X log⌝) ∨ ∃ pend, Ch.O pend x ∗
          ⌜apply.closeOk c rq log E.lg T X (mvcc.commitLog log pend)⌝) ={⊤}=∗ E.Pk d ∗ Post)))
       else iprop(True)) ⊢ apply.bkToks v3 E Ch c rq log T X Pre Q Post cl BLf := by
  iintro ⟨Hw, Hr, Hc⟩
  iunfold apply.bkToks
  rw [hloan, hd]
  iintro %B HT
  iunfold srvBkTie at HT
  icases HT with %hB
  subst hB
  iframe Hw Hr
  isplitr [Hc]
  · iunfold srvBkTie; ipureintro; rfl
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  rw [ite_eq_right (hnl rfl)]
  iexact Hc

/-- (2026-12-14, #92 7705547907) `bkToks_srv` at a lease-primary request: the hook's run and the lease-primary close
(`apply.lpCl`). -/
theorem bkToks_srvLP {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : apply.AEnv GF) (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d)
    {c : apply.Chain} {rq : apply.IRRModel} {log : mvcc.Log} (T : List w64) (X : apply.Outcome → Prop)
    (Pre Q Post : IProp GF) {cl : w64} (hl : apply.dispatchKind rq = .leasePrimary) :
    apply.bkWT d ∗ apply.bkRT d ∗
      (if v3 then iprop(mvcc.api.hookRun (E.Pk d) E.f Pre Q (BLf d) ∗ apply.lpCl (E.Pk d) Q Post d E.γck cl)
       else iprop(True)) ⊢ apply.bkToks v3 E Ch c rq log T X Pre Q Post cl BLf := by
  iintro ⟨Hw, Hr, Hc⟩
  iunfold apply.bkToks
  rw [apply.cmpLoanRev_other v3 Ch rq (by rw [hl]; decide)]
  rw [hd]
  iintro %B HT
  iunfold srvBkTie at HT
  icases HT with %hB
  subst hB
  iframe Hw Hr
  isplitr [Hc]
  · iunfold srvBkTie; ipureintro; rfl
  rw [ite_eq_left hl]
  iexact Hc

/-- (2026-12-14) **The hook's data at another family of the same batch-lock resource**: with an entry in flight the
protocol holds the batch token (`flightInv`), with which `hookDone γ TM` is `batchLockInv γ TM`, hence `batchLockInv γ TM'`;
its rows at `TM'` come out, the token goes back. -/
theorem hookDone_convQ (γ : ApplyNames) (q : Qp) (s : ApplyState) (hp : s.pending = true) (Lk : TLink GF)
    (TM TM' : MetaCI → IProp GF) (hTMe : batchLockInv (GF := GF) γ TM = batchLockInv γ TM') :
    inv applyN (consInv (GF := GF) γ TRow.triv Lk) ⊢ hookDone γ TM -∗ applyThreadQ γ q s ={⊤}=∗
      applyThreadQ γ q s ∗ ∃ mm : MetaCI, ghostVar γ.mt (1 : Qp).half mm.1 ∗ TM' mm ∗ applyRegdF γ ∗
        (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ) := by
  iintro #Hinv Hd Hst
  iapply (consInv_keepQ γ q s Lk _ _ (by
    iintro ⟨Hd, HL, Hrel⟩
    iunfold flightInv at Hrel
    rw [hp]
    icases Hrel with ⟨Htok, Hpure⟩
    iunfold hookDone at Hd
    icases Hd with ⟨%mm, Hmt, HTM, Hreg, Hwd⟩
    ihave Hb : batchLockInv (GF := GF) γ TM $$ [Hmt HTM Htok Hreg Hwd]
    · iunfold batchLockInv; iexists mm; iframe Hmt HTM Htok Hreg Hwd
    ihave Hb : batchLockInv (GF := GF) γ TM' $$ [Hb]
    · rw [← hTMe]; iexact Hb
    iunfold batchLockInv at Hb
    icases Hb with ⟨%mm', Hmt, HTM, Htok, Hreg, Hwd⟩
    imodintro
    iframe HL
    isplitl [Hmt HTM Hreg Hwd]
    · iexists mm'; iframe Hmt HTM Hreg Hwd
    iunfold flightInv
    rw [hp]
    dsimp only
    iframe Htok Hpure)) $$ Hinv Hd Hst

/-- A close that does not update the last-write halves preserves the
rebuilt metadata row by framing it. -/
theorem lpClose_frameRow {Ctx P Q S R : IProp GF} {row : MetaCI → IProp GF}
    (close : Ctx ⊢ P -∗ Q -∗ S ={⊤}=∗ R) :
    Ctx ⊢ ∀ mm, row mm -∗ P -∗ Q -∗ S ={⊤}=∗ row mm ∗ R := by
  iintro H %mm HTM HP HQ HS
  imod close $$ H HP HQ HS with HR
  imodintro
  iframe HTM HR

set_option maxHeartbeats 1000000 in
/-- (2026-12-14, #92 7705547907, coordinator-E #84 7703922381) **The lease-primary close at the server's hook**
(`apply.lpCl`, at the claim `c` the apply thread holds): the accessor reads the batch lock's claim row off the hook's
data (at the backend's family `metaTMR`, `hookDone_convQ`), whose `½` agrees with the thread's `⅜` on `c`; after the put,
the link's `hput` moves the claim ghost (the row's `½`, the thread's `⅜` and the link's slot) to `c + 1`, the row is
rebuilt at the put's bytes, and `hclose` closes the entry with the thread's `⅜`. -/
theorem lpCl_link (qo : Option Qp) (γ : ApplyNames) (TM : MetaCI → IProp GF) (Lk : TLink GF) (γw : GName)
    (m : EntryModel) (st : ApplyState) (ci : Loc) (b : GoInterface) (rt : w64)
    (dB : mvcc.KBReal) (TMs : TMFam GF) (R : IProp GF) (hTMc : tmClaimLaw (GF := GF) TMs R) (c : w64)
    (hTMe : batchLockInv (GF := GF) γ TM =
      batchLockInv γ (TMs γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True))))
    (hK : ciKeys dB.P)
    (Ctx : IProp GF) [Persistent Ctx]
    (hinv : Ctx ⊢ inv applyN (consInv (GF := GF) γ TRow.triv Lk))
    (hput : Ctx ⊢ lendRead γw false -∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗
      applyThreadOpt γ qo { st with k := m.index, pending := true })
    (hclose : Ctx ⊢ ∀ mm, TM mm -∗
      unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      TM mm ∗
      applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1)) :
    iprop(□ R ∗ Ctx) ⊢ apply.lpCl (batchLockInv γ TM)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗
        ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
      dB γ.ph.ck c := by
  iintro ⟨#HR, #Hc⟩
  ihave #Hinv := hinv $$ Hc
  iunfold apply.lpCl
  iintro %stB Hlk ⟨Hdone, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩ H38
  ihave Hst : applyThreadQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } $$ [Hst]
  · rw [← applyThreadOpt_eq_Q]; iexact Hst
  imod (hookDone_convQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } rfl Lk TM _ hTMe)
    $$ Hinv Hdone Hst with ⟨Hst, %mm, Hmt, HTM, Hreg, Hwd⟩
  ihave Hst : applyThreadOpt γ qo { st with k := m.index, pending := true } $$ [Hst]
  · rw [applyThreadOpt_eq_Q]; iexact Hst
  ihave #HT : iprop(True : IProp GF) $$ []
  · itrivial
  icases (hTMc γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True)) hK dB.be stB mm)
    $$ [Hlk HTM] with ⟨Hlk, Hhk, %Hmm, HLck, Hrep⟩
  · iframe Hlk HTM; iexact HR
  iunfold metaCk at HLck
  ihave %e := dghostVar_agree _ _ _ _ _ $$ HLck H38
  imodintro
  iframe Hlk Hhk H38
  isplitr
  · ipureintro; exact e
  iintro %v %hv Hhk1 H38
  ihave HLck : dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c $$ [HLck]
  · rw [← e]; iexact HLck
  imod (hput) $$ Hc Hl HLck H38 Hst with ⟨Hl, HLck, H38, Hst⟩
  have hS1 : claimOfP dB.P (claimPutS stB.S v) = c + W64 1 := by
    rw [claimOfP_KB]
    unfold claimPutS
    rw [backend.dget_put, if_pos ⟨rfl, rfl⟩]
    exact hv
  ihave HTM := Hrep $$ %(claimPutS stB.S v) Hhk1 %(metaIs_put_claim Hmm) %(metaRaftTermOf_put_claim _ _) [HLck]
  · iunfold metaCk; rw [hS1]; iexact HLck
  imodintro
  iframe H38
  iexists iprop(ghostVar γ.mt (1 : Qp).half mm.1 ∗
    TMs γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True)) mm ∗ applyRegdF γ ∗
    (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ) ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
    ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead γw false ∗ unbumpWit γw)
  isplitl [Hmt HTM Hreg Hwd Hst Happ Hrtm Hbe Hl Hu]
  · iframe Hmt HTM Hreg Hwd Hst Happ Hrtm Hbe Hl Hu
  iintro ⟨Hmt, HTM, Hreg, Hwd, Hst, Happ, Hrtm, Hbe, Hl, Hu⟩ H38
  ihave Hst : applyThreadQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } $$ [Hst]
  · rw [← applyThreadOpt_eq_Q]; iexact Hst
  ihave Hdone : hookDone γ (TMs γ.ph dB.γB dB.P iprop(True) (fun _ => iprop(True))) $$ [Hmt HTM Hreg Hwd]
  · iunfold hookDone; iexists mm; iframe Hmt HTM Hreg Hwd
  imod (hookDone_convQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } rfl Lk _ TM hTMe.symm)
    $$ Hinv Hdone Hst with ⟨Hst, %mm', Hmt, HTM, Hreg, Hwd⟩
  ihave Hst : applyThreadOpt γ qo { st with k := m.index, pending := true } $$ [Hst]
  · rw [applyThreadOpt_eq_Q]; iexact Hst
  imod (hclose) $$ Hc %mm' HTM Hu H38 Hst with ⟨HTM, Hst, Htok, Hu, H38⟩
  imodintro
  iframe Hst Happ Hrtm Hbe Hl Hu H38
  iunfold batchLockInv
  iexists mm'
  iframe Hmt HTM Htok Hreg Hwd

/-- (2026-12-14) `lpCl_link`'s put at the server's link (`srvLink_lpPut` inside `consInv`). -/
theorem lpPut_srvOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hpA : uint.Z γr.raft.ai0 + A.length = uint.Z st.p)
    (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) (hnw : c + W64 1 ≠ c) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ lendRead γw false -∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c -∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) ∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } := by
  iintro ⟨#Hinv, #Hp, #Hb⟩ Hl H1 H2 Hst
  rw [applyThreadOpt_eq_Q]
  imod (consInv_keepQ γ (qo.getD (1 : Qp).half) { st with k := m.index, pending := true } (srvLink γr.raft.raft γw)
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) c ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) c ∗ srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m]))
    iprop(lendRead γw false ∗ dghostVar γ.ph.ck (DFrac.own (1 : Qp).half) (c + W64 1) ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1)) (by
      iintro ⟨⟨Hl, H1, H2, #Hp, #Hb⟩, HL, Hrel⟩
      imod (srvLink_lpPut γ γw γr E { st with k := m.index, pending := true } A m c rfl hpA hcS hnw)
        $$ [$Hp $Hb $Hl $H1 $H2 $HL] with ⟨Hl, H1, H2, HL⟩
      imodintro; iframe Hl H1 H2 HL Hrel)) $$ Hinv [Hl H1 H2] Hst with ⟨Hst, Hl, H1, H2⟩
  · iframe Hl H1 H2 Hp Hb
  imodintro; iframe Hst Hl H1 H2

/-- (2026-12-14) `lpCl_link`'s close at the server's link (`closeIdLP_srvQ`). -/
theorem lpClose_srvOpt (qo : Option Qp) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (A : List EntryModel) (m : EntryModel) (st : ApplyState) (c : w64)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1)
    (hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
      uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A) (hcS : kvClaim γr.kv (A ++ [m]) = c + W64 1) :
    iprop(inv applyN (consInv (GF := GF) γ TRow.triv (srvLink γr.raft.raft γw)) ∗ srvLatePub γw γr E ∗
      srvRLogLb γr.raft (A ++ [m])) ⊢ unbumpWit γw -∗ dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) -∗
      applyThreadOpt γ qo { st with k := m.index, pending := true } ={⊤}=∗
      applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ token γ.pend ∗ unbumpWit γw ∗
      dghostVar γ.ph.ck (DFrac.own apply.claimFrac38) (c + W64 1) := by
  obtain ⟨-, hi, hlt, -, -⟩ := hpre
  have hk : uint.Z ({ st with k := m.index, pending := true } : ApplyState).k =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).p + 1 := by
    dsimp only; rw [hi] at hlt ⊢; word
  have hlen' : uint.Z γr.raft.ai0 + A.length + 1 =
      uint.Z ({ st with k := m.index, pending := true } : ApplyState).k := by dsimp only; omega
  iintro ⟨#Hinv, #Hp, #Hb⟩ Hu H38 Hst
  rw [applyThreadOpt_eq_Q, applyThreadOpt_eq_Q]
  rw [← hcS]
  iapply (closeIdLP_srvQ (qo.getD (1 : Qp).half) γ _ γr γw E A m rfl hk hlen' hid) $$ Hinv Hp Hb Hu H38 Hst

/-- **The applier state with the tie's tokens, as `kvSpecL` takes it** (`apply.kvOwnPre_of_toks`). -/
theorem applyKV_kvOwnPre {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin) (ua : GoInterface)
    (x : apply.ApplyKV) {rq : apply.IRRModel} (T : List w64) {X : apply.Outcome → Prop} (Pre Q Post : IProp GF) :
    apply.applyKV { E with win := wn } Ch ua x ∗ apply.bkToks v3 E Ch x.chain rq x.log T X Pre Q Post cl BLf ∗ Pre ∗
      apply.revokeTransfer v3 E rq T X cl ⊢
      ∃ p : Loc, ⌜ua = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
        apply.uberOwn { E with win := wn } Ch p x.chain ∗ apply.kvOwnPreRev false v3 { E with win := wn } Ch x.chain rq x.log T X Pre Q Post cl BLf ∗
        apply.cmpOwn { E with win := wn } x.crev Ch.loan := by
  have h : apply.bkToks v3 E Ch x.chain rq x.log T X Pre Q Post cl BLf = apply.bkToks v3 { E with win := wn } Ch x.chain rq x.log T X Pre Q Post cl BLf := rfl
  rw [h]
  iintro ⟨Hkv, Ht, HP,Htransfer⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hp, Ho, Hk, Hc⟩
  iexists p
  iframe Ho Hc
  isplitr
  · ipureintro; exact Hp
  simp only [apply.kvOwnPreRev,Bool.false_eq_true,↓reduceIte]
  isplitr [Htransfer]
  rotate_left
  · iExactEq Htransfer; rfl
  iapply apply.kvOwnPre_of_toks
  iframe Hk Ht HP

/-- (T10 step 2) The `v3` post without its no-lock fact (step 3 reads it). -/
theorem cPost_true_orPre (Pre Post : IProp GF) (φ : Prop) :
    apply.cPost true Pre Post φ ⊢ Post ∨ Pre := by
  simp only [apply.cPost, ↓reduceIte]
  iintro (H | ⟨H, -⟩)
  · ileft; iexact H
  · iright; iexact H

/-- A wand's premise weakened: `⊢ ∀ x, P' -∗ R x` and `P ⊢ P'` give `⊢ ∀ x, P -∗ R x` (a triple's precondition, its
continuation and `WP` kept as they are, so that they are compared up to definitional unfolding). -/
theorem forall_wand_pre {PROP : Type _} [BI PROP] {A : Type _} {P P' : PROP} {R : A → PROP} (hP : P ⊢ P')
    (h : ⊢ ∀ x, P' -∗ R x) : ⊢ ∀ x, P -∗ R x := by
  iintro %x HP
  iapply h
  iapply hP
  iexact HP

/-- (D67 lead 24) `ccOk` at `cc := false` for a request outside the cluster-save and revocation branches. -/
theorem ccOk_false_nc {v3 : Bool} {E : apply.AEnv GF} {rq : apply.IRRModel}
    (h1 : apply.dispatchKind rq ≠ .clusterVersionSet) (h2 : apply.dispatchKind rq ≠ .clusterMemberAttrSet)
    (h3 : apply.dispatchKind rq ≠ .leaseRevoke) (h4 : apply.dispatchKind rq ≠ .alarm) :
    apply.ccOk false v3 E rq :=
  ⟨fun h => absurd h (by decide), fun _ _ hc => by rcases hc with (h | h | h) | h <;> contradiction⟩

/-- `apply.Apply.specRec` at the apply thread's lessor window `wn` (auth-lease S4 item 7b, 2026-11-17): the triple at
`{ E with win := wn }`, with the resources that do not read the window at `E` (definitionally the same); at `cc := false`
(D67 lead 24), the ordinary `bkToks`, its `ccOk` a premise. -/
theorem Apply_specRec_win (h : apply.Apply.specRec (GF := GF) (hG := hG)) :
    ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
  apply.ccOk false v3 E rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.applierFor ua E Ch ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.bkToks v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl apply.bkRd ∗ Pre ∗
      apply.applyKV { E with win := wn } Ch ua x ∗ apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq ∧ (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3 ∧
        apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt wn rq x.log T) ∧ (E.lg = false → wn = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗
      srvApi.kvLogLb E.γs F ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3 }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ RD ∗ E.FS ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out (apply.grantIdsA rq v3 out T)) ∗
        apply.everOwn E (apply.grantIdsA rq v3 out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRestA T rq v3 out
          (apply.grantRestA t rq v3 out (apply.restOut rq v3 out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq v3 T out⌝ ∗ apply.grantResA E rq out ar ∗
        apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧
          (∀ o sk, out = .dispatched o sk → apply.chainAfterAt rq v3 rs x.chain x'.chain) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }} := by
  intro lg e m ua w v3 E wn Pre Q Post x rq id RD K G ot F rs T U cl hcc
  refine forall_wand_pre (P' := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.applierFor ua E Ch ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.bkToks v3 E Ch x.chain rq x.log T (fun _ => True) Pre Q Post cl apply.bkRd ∗ Pre ∗
      apply.applyKV { E with win := wn } Ch ua x ∗ apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq ∧ (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3 ∧
        apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt wn rq x.log T) ∧ (E.lg = false → wn = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗
      srvApi.kvLogLb E.γs F ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ ⌜apply.ccOk false v3 E rq⌝ ∗ E.RO rs ∗
      apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3)) ?_
    (h lg e m ua w v3 false { E with win := wn } Ch Pre Q Post x rq id RD K G ot F rs T U cl)
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21,
    H22, H23, H24, H25, H26, H27, H28, H29⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  ipureintro; exact hcc

/-- `Apply_specRec_win` at `cc := true` (D67 lead 24): the installed writer's cluster save, its tokens `bkToksC` (the
hook's run and the writer's one close, `restWrCl`). -/
theorem Apply_specRec_winC (h : apply.Apply.specRec (GF := GF) (hG := hG)) :
    ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
  apply.ccOk true v3 E rq →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.applierFor ua E Ch ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.bkToksC v3 E rq rs Pre Q Post apply.bkRd ∗ Pre ∗
      apply.applyKV { E with win := wn } Ch ua x ∗ apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq ∧ (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3 ∧
        apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt wn rq x.log T) ∧ (E.lg = false → wn = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗
      srvApi.kvLogLb E.γs F ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3 }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗ RD ∗ E.FS ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out (apply.grantIdsA rq v3 out T)) ∗
        apply.everOwn E (apply.grantIdsA rq v3 out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq v3 o t⌝ ∗ E.RO (apply.revokeRestA T rq v3 out
          (apply.grantRestA t rq v3 out (apply.restOut rq v3 out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq v3 T out⌝ ∗ apply.grantResA E rq out ar ∗
        apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧
          (∀ o sk, out = .dispatched o sk → apply.chainAfterAt rq v3 rs x.chain x'.chain) ∧
          apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }} := by
  intro lg e m ua w v3 E wn Pre Q Post x rq id RD K G ot F rs T U cl hcc
  refine forall_wand_pre (P' := iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.applierFor ua E Ch ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.bkToksC v3 E rq rs Pre Q Post apply.bkRd ∗ Pre ∗
      apply.applyKV { E with win := wn } Ch ua x ∗ apply.certPreV v3 E x.chain rq x.log ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq ∧ (v3 = true → apply.cmpAdmit x.log rq) ∧ apply.dispatchModeOk E.authMode cl rq v3 ∧
        apply.restReqOk v3 rq rs ∧ apply.restAlarmOk rq v3 rs⌝ ∗
      ⌜(E.lg = true → v3 = true → apply.winTgt wn rq x.log T) ∧ (E.lg = false → wn = none)⌝ ∗
      □ (⌜v3 = true⌝ → apply.cmpPermRq E rq) ∗ □ (⌜v3 = true⌝ → apply.grantPermRq E rq) ∗
      apply.ltHalf E T ∗ apply.everOwn E U ∗ □ (⌜v3 = true⌝ → apply.grantFresh E rq U) ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗
      srvApi.kvLogLb E.γs F ∗ E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ ⌜apply.ccOk true v3 E rq⌝ ∗ E.RO rs ∗
      apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.lpWT E rq cl v3 ∗ apply.lpEv E rq cl T v3 Post ∗ apply.grantEv E x.chain rq cl T v3)) ?_
    (h lg e m ua w v3 true { E with win := wn } Ch Pre Q Post x rq id RD K G ot F rs T U cl)
  iintro ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, H19, H20, H21,
    H22, H23, H24, H25, H26, H27, H28, H29⟩
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29
  ipureintro; exact hcc

variable [apkg_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- `srvUberOn_kv` at the apply thread's window `wn` (auth-lease S4 item 7b): the row's KV contract at
`{ E with win := wn }` (the base's resources do not read the window). -/
theorem srvUberOn_kv_win (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (hM : E.authMode = .on γa) (γc : auth.AuthBkNames) :
    srvUberOn (GF := GF) s ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        apply.uberKVC ua { E with win := wn } (srvApi.srvChan γA lw) (.quota .backend) (auth.latestResC stl (.on γa) γc) :=
  srvUberOn_kv s { E with win := wn } γa ua hM γc

/-- `srvUberOn_adm` at the apply thread's window `wn` (as `srvUberOn_kv_win`). -/
theorem srvUberOn_adm_win (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (hM : E.authMode = .on γa)
    (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    srvUberOn (GF := GF) s ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗
      □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberAdmC ua { E with win := wn } (srvApi.srvChan γA lw) (adminWC stl bel γa Pk E.f T Wb)
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G :=
  srvUberOn_adm s { E with win := wn } γa ua stl bel T Pk Wb hM hPk

/-- `apply.Apply.kvSpecL` at the apply thread's lessor window `wn` (auth-lease S4 item 7b, 2026-11-17): the triple at
`{ E with win := wn }`, with the resources that do not read the window at `E` (definitionally the same). -/
theorem Apply_kvSpecL_win (h : apply.Apply.kvSpecL (GF := GF) (hG := hG)) :
    ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (ci : apply.Chain) (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (T : List w64) (cl : w64) (cap : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberKVC ua { E with win := wn } Ch ci L ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
        apply.uberOwn { E with win := wn } Ch p x.chain ∗ apply.kvOwnPreRev false v3 { E with win := wn } Ch x.chain rq x.log T
          (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T)) Pre Q Post cl apply.bkRd ∗
        apply.cmpOwn { E with win := wn } x.crev Ch.loan) ∗
      apply.certPreVW v3 E x.chain rq x.log (fun oc => And (Not (apply.claimSkips cl rq v3))
        (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) oc)) ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq⌝ ∗ ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → apply.winTgtL E.authMode hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log wn T) ∧
          (E.lg = false → wn = none)⌝ ∗
      srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
      E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.ltHalf E T ∗ apply.revokeOwn E rq ∗ L hs ∗
      ⌜x.chain = apply.alarmChain E.authOn cap false ∧ apply.authKVKind (apply.dispatchKind rq) = true ∧
        (v3 = true → apply.dispatchKind rq = .leaseRevoke → ¬ apply.claimSkips cl rq v3 → E.PrB = fun _ _ => iprop(True))⌝ ∗
      apply.claimHalf E cl ∗ apply.lrOwn E }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗
      apply.applyTok E ∗ apply.bkRTOf E ∗
      RD ∗ E.FS ∗ apply.revokeOwn E rq ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
        E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        L hs ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true →
          apply.capOut cap rq (apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log) o⌝ ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }} :=
  fun lg e m ua w v3 E wn Pre Q Post x rq id RD K G ot F rs ci L hs T cl cap => h lg e m ua w v3 { E with win := wn } Ch Pre Q Post x rq id RD K G ot F rs ci L hs T cl cap

/-- **The apply thread's rejected put, why, at the entry's state** (`putRejTie`; error reasons, 2026-12-22): `Apply`'s
`putWhyAr` at the latest state `st` of the history half `hs` it held, the outcome decided there (`kvOutL`): the put's
lease is `0`, which attaches no key (`mvcc.leaseItemsOf_ne_zero`), so a permission of the put was refused. -/
theorem putRejTie_of_why (M : auth.AuthMode) (γa : auth.AuthNames) (hM : M = .on γa) (hs : List auth.AuthState)
    (st : auth.AuthState) (hl : hs.getLast? = some st) (ar : Loc) (rq : apply.IRRModel) (log : mvcc.Log)
    (out : apply.ApplyOut)
    (h : ∀ b, out = .dispatched (.rejected .auth) b →
      apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq log (.rejected .auth)) :
    apply.putWhyAr M hs (auth.authInfoM (apply.principalOf rq)) rq ar out ⊢ putRejTie (GF := GF) ar rq st out := by
  subst hM
  unfold apply.putWhyAr putRejTie
  iintro #H !> %o %skip %hc
  have hr : apply.refusedL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (apply.putPerms o) := by
    have hx := h _ hc.2.2.2
    unfold apply.kvOutL at hx
    rw [hc.1] at hx
    obtain ⟨o', ho', hx⟩ := hx
    rw [hc.2.1] at ho'; cases ho'
    rcases hx with ⟨-, hr | ⟨id, hid, hr⟩⟩ | ⟨hq, -⟩
    · exact hr
    · rw [List.mem_singleton.1 hid, hc.2.2.1] at hr
      exact (apply.leaseRefusedL_none_false γa hs st hl _ _ _ (fun k => mvcc.leaseItemsOf_ne_zero _ _) hr).elim
    · exact absurd rfl (chainStep_quota_not_auth rq log _ hq)
  ihave ⟨%v, #Hv, #Hw⟩ := H $$ %o %skip %(⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hr⟩)
  iexists v
  iframe Hv
  iunfold apply.permsRefusedL at Hw
  ihave ⟨%p, %hp, #Hp⟩ := Hw $$ %st %hl
  iunfold auth.permRefusedAt at Hp
  iunfold permRejAt
  icases Hp with ⟨%hen, Hp⟩
  isplitr
  · ipureintro; exact hen
  icases Hp with (⟨#He, %h0⟩ | ⟨#He, %h0⟩ | ⟨#He, %h0⟩)
  · ileft; iframe He; ipureintro; exact h0
  · iright; ileft; iframe He; ipureintro; exact h0
  · iright; iright; iframe He; ipureintro
    exact ⟨h0.1, h0.2.1, p, by simpa [reqPerms, hc.1, hc.2.1] using hp, h0.2.2⟩

/-- **No admin request in a committed log of an auth-off deployment** (D11 (b) (β′), lemma (i); ledger 2026-12-12,
E #92 7652279701): with `γk.au = false`, no entry of a committed log `B` decodes to a request of an admin dispatch kind
(`kvInv`'s `γk.au = false → noAdminAbove γk.c0 L`, S-AU: every entry of the server's log `L` lies above `c0`, as
`srvIdxOkW γ.ai0 L` and `c0 ≤ ai0`; carried from `L` to `B` by `srv_entry_transfer`, as `kv_log_plain_on`). It covers
every entry the apply thread applies, the restart's replay included (both are entries of a `srvRLogLb`). -/
theorem kv_log_noAdmin_off (γ : ServerRaftNames) (γk : KVNames) (B : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ B ={⊤}=∗
      ⌜γk.au = false → ∀ m ∈ B, m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
        authOffKind (apply.dispatchKind rq) = false⌝ := by
  iintro #Hinv #Hr #HB
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L B $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave %HBi := srvRLogLb_idx γ B $$ HB
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  intro hau
  have hna := Hok.2.2.2.2.2.2.2.2.2 hau
  have habove := srvIdxOkW_above γ.ai0 γk.c0 L Hp.1 Hok.2.2.2.1
  refine srv_entry_transfer γ.ai0 B L
    (fun m => m.typ = W32 0 → m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
      authOffKind (apply.dispatchKind rq) = false) ?_ ?_ ?_ HBi Hp.2.2 ?_
  · intro m m' he h ht hd rq hdec
    have h1 := congrArg LogEntry.type he
    have h2 := congrArg LogEntry.data he
    simp only [EntryModel.toLE] at h1 h2
    exact h (h1 ▸ ht) (h2 ▸ hd) rq (h2 ▸ hdec)
  · intro m _ hd _ h; exact absurd hd h
  · intro m ht _ h0; rw [ht] at h0; exact absurd h0 (by decide)
  · intro m hm ht hd rq hdec
    exact hna m hm rq ht hd hdec (habove m hm)

/-- **The admin gate at an admin entry** (D11 (β′), ledger amendment 2, 2026-12-12; I-L): with the environment's gate
tied to the KV names' auth flag (`srvKVInvs`'s `E.adminGate = (γk.au = true)`), an entry of an admin kind that needs the
admin permission passes the gate: `au = true` is the gate; `au = false` is refuted by lemma (i) (`kv_log_noAdmin_off`:
no such entry in an auth-off deployment's committed log). -/
theorem adminGate_of_noAdmin {E : apply.AEnv GF} {γk : KVNames} {rq : apply.IRRModel}
    (hg : E.adminGate = (γk.au = true))
    (hn : γk.au = false → adminDispatchKind (apply.dispatchKind rq) = false) (hadm : apply.adminKindOk rq) :
    apply.needAdminPermission rq = true → E.adminGate := by
  intro hna
  rw [hg]
  cases hau : γk.au
  · have h1 := hn hau
    rw [adminDispatchKind_of_adminKindOk rq hadm hna] at h1
    cases h1
  · rfl

/-- `adminEntryOn.spec` at the apply thread's lessor window `wn` (auth-lease S4 item 7b, 2026-11-17): the triple at
`{ E with win := wn }`, with the resources that do not read the window at `E` (definitionally the same). -/
theorem adminEntryOn_win (h : adminEntryOn.spec (GF := GF) (hG := hG)) :
    ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState) (TL : List w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
    E.authMode = .on γa → apply.noSideEffect rq = false → E.Pk = (fun _ => Pk) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        Perennial.EtcdGrove.apply.uberAdmC ua { E with win := wn } Ch (adminWC stl bel γa Pk E.f T Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) AG ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        apply.bkToks v3 E Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl BLf ∗ Pre ∗
        apply.applyKV { E with win := wn } Ch ua x ∗ apply.applyTok E ∗
        ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (apply.needAdminPermission rq = true → AG) ∧ (apply.needAdminPermission rq = true → BLf = apply.noRd)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn)⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E ∗ (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
          ⌜apply.applyStep rq v3 x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
          apply.applyResultIs rq v3 x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
          apply.adminRejErr ar out ∗
          E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
          ∃ (hs' : List auth.AuthState) (st' : auth.AuthState),
            auth.authOwnFu γa hs' ∗ auth.tieRes stl (.on γa) hs' ∗
            ⌜hs'.getLast? = some st' ∧ (if v3 then adminStateR rq st st' else st' = st)⌝ ∗
            apply.cPost v3 Pre Post (st' = st) ∗
            (if v3 then adminTieAr ar rq st st' out else iprop(True)) ∗
          (if v3 then adminAuthnAr γa ar rq out else iprop(True)) }} :=
  fun AG lg e m ua w v3 E wn Pre Q Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs TL BLf cl hM hn hPk =>
    h AG lg e m ua w v3 { E with win := wn } Ch Pre Q Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs TL BLf cl hM hn hPk

set_option hygiene false in
/-- `tail_skip` at the link `links` (`nops.move`/`nops.advance`, `NormalLinkOps`): the deferred update after an entry
processed with no writes, then the postcondition. -/
local macro "tail_skipG" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt { st with p := m.index } Hp
      (links γr k0 ρ.lw) (nops.move γ γr k0 ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_true hce]
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  wp_apply hGT e m
  · iexact He
  (try wp_auto)
  obtain ⟨hlp, hle, hlpend⟩ := stLoaded_fields γ { st with p := m.index }
  wp_apply_core (wp_ci_advanceOpt (qo := qo) (Rw := TRow.triv) hS _ γ ci (stLoaded γ { st with p := m.index }) m.index m.term rt
      (by rw [hlpend]; exact Hp) (by rw [hlp]; exact Int.le_refl _)
      (by rw [ciEff_stLoaded]; exact hce) (links γr k0 ρ.lw)
      (nops.advance γ γr k0 ρ.lw _ _)) $$ [Hst Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hrtm
    iright; imodintro; iapply (hCIK.2 _ _ _ _ _ _); iexact HcpT
  iintro Hst Hrtm
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (first | (ihave Hrights := (applyRights_ticket tk s γ E γr m.index m.index).2 $$ [Htok HTicket]
            · iframe Htok HTicket
            iframe Hrights)
         | (try iframe Htok))
  iexists st.eff
  have hfin : { stLoaded γ { st with p := m.index } with k := m.index } =
      ({ k := m.index, p := m.index, eff := st.eff, pending := false } : ApplyState) := by
    unfold stLoaded; split <;> simp [Hp]
  rw [hfin] at *
  iexact Hst))

theorem srvUberOn_kv_winLoan (loan : Bool) (hkit : loan = true → uberKitM (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (hM : E.authMode = .on γa) (γc : auth.AuthBkNames) :
    srvUberOn (GF := GF) s ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ srvUberBase s ua E { srvApi.srvChan γA lw with loan := loan } ⊢
      ∃ stl : Loc, srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        apply.uberKVC ua { E with win := wn } { srvApi.srvChan γA lw with loan := loan } (.quota .backend) (auth.latestResC stl (.on γa) γc) := by
  cases loan
  · rw [show ({ srvApi.srvChan (GF := GF) γA lw with loan := false } : apply.KChan GF) = srvApi.srvChan γA lw from rfl]
    iintro ⟨#Hu,-,Hb⟩
    iapply srvUberOn_kv_win (γA := γA) (lw := lw) s E wn γa ua hM γc $$ [$Hu $Hb]
  · iintro ⟨-,H⟩
    iapply srvUberOn_kv_winKit (Ch := { srvApi.srvChan γA lw with loan := true }) (hkit rfl) s E wn γa ua hM γc $$ H

theorem srvUberOn_adm_winLoan (loan : Bool) (hkit : loan = true → uberKitM (GF := GF) (hG := hG))
    (s : Loc) (E : apply.AEnv GF) (wn : Option lease.LWin) (γa : auth.AuthNames)
    (ua : GoInterface) (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (hM : E.authMode = .on γa)
    (hPk : E.Pk = fun _ => Pk) {G : Prop} :
    srvUberOn (GF := GF) s ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ srvUberBase s ua E { srvApi.srvChan γA lw with loan := loan } ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗
      □ (apply.bkWTFor E -∗ Wb) ∗
      apply.isAuthStepsX (auth.authIface stl) Pk E.f (.on γa) (auth.tieRes stl (.on γa))
        (adminW stl bel (.on γa) Pk E.f (auth.authWTok T) Wb) Wb E.RD G ⊢
      apply.uberAdmC ua { E with win := wn } { srvApi.srvChan γA lw with loan := loan } (adminWC stl bel γa Pk E.f T Wb)
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
        (auth.latestResC stl (.on γa) T) G := by
  cases loan
  · rw [show ({ srvApi.srvChan (GF := GF) γA lw with loan := false } : apply.KChan GF) = srvApi.srvChan γA lw from rfl]
    iintro ⟨#Hu,-,Hb⟩
    iapply srvUberOn_adm_win (γA := γA) (lw := lw) s E wn γa ua stl bel T Pk Wb hM hPk (G := G) $$ [$Hu $Hb]
  · iintro ⟨-,H⟩
    iapply srvUberOn_adm_winKit (Ch := { srvApi.srvChan γA lw with loan := true }) (hkit rfl) s E wn γa ua stl bel T Pk Wb hM hPk (G := G) $$ H

/-- On the ordinary channel the hook leaves the unbumped witness with
the thread. The compaction caller treats the intermediate assertion as private. -/
theorem normalCmpOps_plain {links : ReadNames → Nat → GName → TLink GF} {qo : Option Qp}
    {CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF}
    {Tripc : Cluster → w64 → w64 → w64 → IProp GF}
    {HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF}
    (nops : NormalLinkOps links qo) (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkS) :
    NormalCmpOps links qo Tripc HkS srvApi.srvChan := by
  intro γ TM γr lw E k0 A m st ci b rt d c rq log T hf hd hpk hrd hlen hpre ht hne _ hdec hcp hid Pre Post
  have hk := hcp.1.1
  have hnl : apply.dispatchKind rq ≠ .leasePrimary := by rw [hk]; decide
  have hcl := kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; exact hnl)
  have hkeep := keepsRestE_kind ht hne hdec (Or.inr (Or.inl hk))
  let Q := iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
    ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead lw false ∗ unbumpWit lw)
  iintro ⟨Hwt,Hrt,-,#Hinv,#Hlp,#HAm,Hhook⟩
  ihave #Hhook := hCIK.1 γ ci γr.raft.raft.cl TM lw #E.f $$ Hhook
  imodintro
  iexists Q
  iapply bkToks_srv (Ch := srvApi.srvChan γ lw) (BLf := apply.bkRd) (c := c) (rq := rq) (log := log)
    (cl := kvClaim γr.kv A) true E d hd T (fun _ => True) Pre Q Post (fun _ => hnl)
    (apply.cmpLoanRev_plain true _ _ rfl) $$ [$Hwt $Hrt]
  simp only [↓reduceIte, hpk]
  isplitr
  · iapply hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM lw E.f d st m.index m.term rt b
      (unbumpWit lw) (apply.bkRd d) hf (fun hr => ⟨(hrd hr).1,(hrd hr).2.1,(hrd hr).2.2,rfl⟩)
    iexact Hhook
  iapply (nops.close γ TM γr lw E k0 A m st ci b rt hlen hpre hkeep (fun _ => hid) hcl
    (by intro h; cases h) (by intro h; cases h)) $$ Hinv Hlp HAm

set_option hygiene false in
/-- Compaction chooses its own intermediate assertion before the Apply call. -/
local macro "hook_preCmpG" : tactic => `(tactic| (
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
  · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
  iunfold srvBeHooked at HbhB
  icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
  obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
  have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
  subst Bh
  ihave #HhkE : HkSp γ ci γr.raft.raft.cl TM ρ.lw #E.f $$ []
  · rw [← HEf]; iexact Hhook
  imod hcmp γ TM γr ρ.lw E k0 A m st ci b rt dB x.chain rq x.log (srvIds E (appliedTableM γr A).ids)
    HEnn Hd (congrFun HEP dB) (fun _ => ⟨hbn, hbP, hbt dB Hd⟩)
    hiA hpre Htyp hdata hv hdec hcp (hidE (by rw [hkeepM]))
    $$ [Hwt Hrt] with ⟨%Qcmp,Hhk⟩
  · iframe Hwt Hrt HkI' Hinv Hlp HAm HhkE
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

set_option hygiene false in
/-- `tail_done` at the link `links` (`nops.move`). -/
local macro "tail_doneG" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt ⟨m.index, m.index, m.index, false⟩ rfl
      (links γr k0 ρ.lw) (nops.move γ γr k0 ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; intro h; exact absurd h hi0
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_false (by unfold ciEff; rw [ite_eq_right hi0]; exact Int.lt_irrefl _)]
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (first | (ihave Hrights := (applyRights_ticket tk s γ E γr m.index m.index).2 $$ [Htok HTicket]
            · iframe Htok HTicket
            iframe Hrights)
         | (try iframe Htok))
  iexists m.index
  have hfin : stLoaded γ ⟨m.index, m.index, m.index, false⟩ =
      ({ k := m.index, p := m.index, eff := m.index, pending := false } : ApplyState) := by
    unfold stLoaded; rw [ite_eq_right hi0]
  rw [hfin] at *
  iexact Hst))

set_option hygiene false in
/-- `tail_any` at the link `links`. -/
local macro "tail_anyG" : tactic => `(tactic| (
  rcases hst1 with rfl | rfl
  · tail_doneG
  · tail_skipG))

/-- Only an entry that took no batch lock can leave the processed index
ahead of the last writer. Its compaction revision and claim must both
agree with the preceding prefix. -/
private theorem skip_metadata (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (hd : apply.irrDecode m.data = some rq) (hc : crevOf γk (A ++ [m]) = crevOf γk A)
    (hp : apply.dispatchKind rq ≠ .leasePrimary) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  refine ⟨hc, ?_⟩
  rw [kvClaim_snoc]
  unfold claimStep
  split <;> simp [hd, hp]

private theorem skip_crev_nonCmp (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hd : apply.irrDecode m.data = some rq) (hc : apply.dispatchKind rq ≠ .compaction) :
    crevOf γk (A ++ [m]) = crevOf γk A := by
  rw [crevOf_snoc]
  unfold kvCrevEntry
  split
  · split
    · rfl
    rw [hd]
    exact apply.dispatchCrev_nonCmp _ _ _ _ hc
  · rfl

set_option hygiene false in
local macro "tail_finishG" sa':term:max lt':term:max : tactic => `(tactic| (
  imod Hj with ⟨%st1, Hst, Happ, Hrtm, Hbe, Hlh, Hub, %hst1⟩
  ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
  ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
  ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub Hq
  iunfold apply.applyTok at Htt
  irename Htt => Hmr
  imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, #Hcert, #Hcx', #Hrcx', %Hwf'⟩
  have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
  have Hwfl : mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63 := by
    obtain ⟨_, hr, h⟩ := Hwf'; exact ⟨(mvcc.api.reach_logWf _ hr).1, h⟩
  imod revAuth_step E x.log x'.log (applyStep_grow Hstep0.1) Hlen ⊤ $$ HRA with ⟨HRA, HMint⟩
  ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) ($sa', x'.log, $lt') $$ [Hka]
  · rw [hmod]; iexact Hka
  ihave ⟨Hka, -, %Hafter⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
  ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x' $sa' _ m.index hiA (by first | exact HcNext | exact hc'.trans (Hxch.trans HchA.symm))
    (crevOf_applyStepOn γr.kv A m rq true x x' out (fun hk => plainEntryOn_cmpOk Hpe Htyp hdata rq hdec hk)
      Htyp hdata hdec (decide_eq_true hv) Hstep0.1 Hxch Hxcr) $$ Hka
  -- (E3t) the auth state after the entry published, for the waiter
  imod srvAuthApplyResB_publish s ua E γa $sa' hM $$ Hb HAR with ⟨HAR, #HpA⟩
  ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
  · iunfold srvRestM
    rw [srvClaimM_snoc_req γr A m rq Htyp hdata hdec hv, srvClaimM_true]
    iframe HRS Hclh Htag
  icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
  · iframe HRS HAm
  imod applied_predepositM s E γr v m.index x.log x'.log Hvi
    (applyStep_prefix rq true x x' out Hstep0.1) (srvClaimM γr (A ++ [m])) $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
  ihave HRS := HRSw $$ Hcq
  imod srvApplyKVW_leasePublished E γr (A ++ [m]) hpreE $$ [HKV HRS HAm] with ⟨HKV, HRS, #HleasePub⟩
  · iframe HKV HRS HAm
  icases srvAppliedPre_log γr v m.index x'.log $$ Hpre with ⟨Hpre, #HLpre⟩
  ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
      srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
      entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
      $$ [HKV Hua Hbo HRD HRA HAR Hrdat Hpre Hka HRS]
  · iexists x', out, $sa'
    iframe Hpre Hka HRS
    isplitl
    · repack
    isplitr
    · ipureintro; unfold entryStep; rw [ite_eq_right hdata]
      exact ⟨rq, id0, hdec, hid, apply.applyStepCl_of HnSk Hstep0.1⟩
    iunfold entryDelivered
    icases Hdel with (%Hwv | #Hg)
    · ileft; ipureintro; right; exact Hwv
    · iright; iexists rq, id0; iframe Hg; ipureintro; exact ⟨hdec, hid⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    tail_anyG
  iunfold apply.resultErrOk at Har
  icases Har with (%Hnull | ⟨%err, #Herr, #HerrIs⟩)
  · exact absurd Hnull Hif
  have Har0 : ar ≠ null := Hif
  ihave HGA := HGA0 $$ %Har0
  ihave HVA := HVA0 $$ %Har0
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perrs
  icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
  have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
    noSpaceTie_of_step _ rq x x' out HxchC Hstep0.1
  ns_test ({ srvApi.srvChan γ ρ.lw with loan := loan })
  iunfold waitInvM at Hwok
  icases Hwok with ⟨⟨%RD0, Hwok⟩, #Hwn⟩
  iunfold isWait at Hwok
  icases Hwok with ⟨%wi, %Hwi, -, #HTrig, -⟩
  subst Hid
  -- the entry at its position after the applied raft log `A`, whose mode-`on` model is the
  -- auth state and the log the entry met
  ihave #Hcl0a : idClaimAny ρ.ids id m.data γf $$ []
  · iunfold idClaimAny; iexists kid0; iexact Hcl0
  ihave #HeW : iprop(entryWitOn E ρ rq x.log sa (kvLeases γr.kv A) (kvAlarms γr.kv.c0 A) (kvClaim γr.kv A)) $$ []
  · iunfold entryWitOn
    iexists A ++ [m], A.length, m, id, γf
    simp only [ReqNames.raft, ReqNames.kv, Hrd]
    iframe HAm Hcl0a
    isplitr
    · ipureintro
      refine ⟨by simp, Htyp, hdec, hid, ?_, by rw [List.take_left' rfl], by rw [List.take_left' rfl]; simp [reqClaim, ReqNames.kv, ReqNames.raft, Hrd]⟩
      rw [List.take_left' rfl, ← Hxl]
    have htk : (A ++ [m]).take (A.length + 1) = A ++ [m] := List.take_of_length_le (by simp)
    rw [htk]; iframe HleasePub
    isplitl
    · rw [← Hafter]
      iexact HpA
    unfold kvModel; rw [← Hafter]; iexact Hcert
  ihave #HT := HTrig $$ %id %(interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)
  ihave %Hot := entryRegd_none_key ρ.wait ρ.ids m ot rq id γf kid0 ⟨hdec, hid⟩ $$ Hreg Hcl0
  -- `Trigger`'s premise for the result, whoever triggers (#89 piece F)
  ihave HP : trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar) $$ [Hdel HRes HTr HMint HAu HGA HVA]
  · iunfold trigPre
    icases Hdel with (%Hwv | #Hg)
    · have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun _ => Hwv
      trig_on
    · cases ot with
      | some t => ileft; iexists t; iunfold waitGoneOpt at Hg; iexact Hg
      | none =>
        have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun h => absurd h (Hot rfl hdata)
        trig_on
  ns_run tail_anyG))

set_option hygiene false in
/-- `tail_on` at the link `links`: the skip of an entry that leaves the rest image alone (`nops.skip`, `HKr :
keepsRestE m` in scope). -/
local macro "tail_onG" sa':term:max lt':term:max hidS:term:max hmeta:term:max : tactic => `(tactic| (
  ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      unbumpWit ρ.lw ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout]
  · ihave Hout := cPost_true_cases _ _ _ $$ Hout
    icases Hout with (⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩ | ⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩, %Hne⟩)
    · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; left; rfl
    · imod nops.skip γ st m.index γr ρ.lw E k0 A m Hp hi hlt hiA.symm HKr $hidS $hmeta $$ Hinv Hlp HAm Hst with Hst
      imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; right; rfl
  tail_finishG $sa' $lt'))

set_option hygiene false in
/-- `tail_onG` at a rest-bucket write (a cluster save, an alarm request): the skip of one that changed nothing (`cops.skip`, at `restAfter_bk_of_leased`). -/
local macro "tail_onC" sa':term:max lt':term:max hidS:term:max : tactic => `(tactic| (
  ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      unbumpWit ρ.lw ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout]
  · ihave Hout := cPost_true_cases _ _ _ $$ Hout
    icases Hout with (⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩ | ⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩, %Hne⟩)
    · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; left; rfl
    · have hbk : (apply.restAfter rq true (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk =
          (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk := by
        have h := Hne.2.2.2.2 0
        rw [apply.revokeRestA_nonRevoke _ _ _ _ _ (by rcases hkC with h | h | h <;> rw [h] <;> decide),
          apply.grantRestA_nonGrant _ _ _ _ _ (by rcases hkC with h | h | h <;> rw [h] <;> decide),
          show ∀ r, apply.restOut rq true out r = apply.restAfter rq true r from fun r => by
            first
              | exact restOut_plainOrCmp rq true x x' out r (Or.inl hp) Hstep0.1
              | exact restOut_alarmGet rq true x x' out r hl Hstep0.1] at h
        exact restAfter_bk_of_leased h
      imod cops.skip γ st m.index γr ρ.lw E k0 A m rq Hp hi hlt hiA.symm Htyp hdata hdec hkC hv hbk $hidS Hkc0
        $$ Hinv Hlp HrIg HAm Hst with Hst
      imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; right; rfl
  imod Hj with ⟨%st1, Hst, Happ, Hrtm, Hbe, Hlh, Hub, %hst1⟩
  ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
  ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
  ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub Hq
  iunfold apply.applyTok at Htt
  irename Htt => Hmr
  imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, #Hcert, #Hcx', #Hrcx', %Hwf'⟩
  have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
  have Hwfl : mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63 := by
    obtain ⟨_, hr, h⟩ := Hwf'; exact ⟨(mvcc.api.reach_logWf _ hr).1, h⟩
  imod revAuth_step E x.log x'.log (applyStep_grow Hstep0.1) Hlen ⊤ $$ HRA with ⟨HRA, HMint⟩
  ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) ($sa', x'.log, $lt') $$ [Hka]
  · rw [hmod]; iexact Hka
  ihave ⟨Hka, -, %Hafter⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
  ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x' $sa' _ m.index hiA (by first | exact HcNext | exact hc'.trans (Hxch.trans HchA.symm))
    (crevOf_applyStepOn γr.kv A m rq true x x' out (fun hk => plainEntryOn_cmpOk Hpe Htyp hdata rq hdec hk)
      Htyp hdata hdec (decide_eq_true hv) Hstep0.1 Hxch Hxcr) $$ Hka
  -- (E3t) the auth state after the entry published, for the waiter
  imod srvAuthApplyResB_publish s ua E γa $sa' hM $$ Hb HAR with ⟨HAR, #HpA⟩
  ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
  · iunfold srvRestM
    rw [srvClaimM_snoc_req γr A m rq Htyp hdata hdec hv, srvClaimM_true]
    iframe HRS Hclh Htag
  icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
  · iframe HRS HAm
  imod applied_predepositM s E γr v m.index x.log x'.log Hvi
    (applyStep_prefix rq true x x' out Hstep0.1) (srvClaimM γr (A ++ [m])) $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
  ihave HRS := HRSw $$ Hcq
  imod srvApplyKVW_leasePublished E γr (A ++ [m]) hpreE $$ [HKV HRS HAm] with ⟨HKV, HRS, #HleasePub⟩
  · iframe HKV HRS HAm
  icases srvAppliedPre_log γr v m.index x'.log $$ Hpre with ⟨Hpre, #HLpre⟩
  ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
      srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
      entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
      $$ [HKV Hua Hbo HRD HRA HAR Hrdat Hpre Hka HRS]
  · iexists x', out, $sa'
    iframe Hpre Hka HRS
    isplitl
    · repack
    isplitr
    · ipureintro; unfold entryStep; rw [ite_eq_right hdata]
      exact ⟨rq, id0, hdec, hid, apply.applyStepCl_of HnSk Hstep0.1⟩
    iunfold entryDelivered
    icases Hdel with (%Hwv | #Hg)
    · ileft; ipureintro; right; exact Hwv
    · iright; iexists rq, id0; iframe Hg; ipureintro; exact ⟨hdec, hid⟩
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    tail_anyG
  iunfold apply.resultErrOk at Har
  icases Har with (%Hnull | ⟨%err, #Herr, #HerrIs⟩)
  · exact absurd Hnull Hif
  have Har0 : ar ≠ null := Hif
  ihave HGA := HGA0 $$ %Har0
  ihave HVA := HVA0 $$ %Har0
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perrs
  icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
  have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
    noSpaceTie_of_step _ rq x x' out HxchC Hstep0.1
  ns_test ({ srvApi.srvChan γ ρ.lw with loan := loan })
  iunfold waitInvM at Hwok
  icases Hwok with ⟨⟨%RD0, Hwok⟩, #Hwn⟩
  iunfold isWait at Hwok
  icases Hwok with ⟨%wi, %Hwi, -, #HTrig, -⟩
  subst Hid
  -- the entry at its position after the applied raft log `A`, whose mode-`on` model is the
  -- auth state and the log the entry met
  ihave #Hcl0a : idClaimAny ρ.ids id m.data γf $$ []
  · iunfold idClaimAny; iexists kid0; iexact Hcl0
  ihave #HeW : iprop(entryWitOn E ρ rq x.log sa (kvLeases γr.kv A) (kvAlarms γr.kv.c0 A) (kvClaim γr.kv A)) $$ []
  · iunfold entryWitOn
    iexists A ++ [m], A.length, m, id, γf
    simp only [ReqNames.raft, ReqNames.kv, Hrd]
    iframe HAm Hcl0a
    isplitr
    · ipureintro
      refine ⟨by simp, Htyp, hdec, hid, ?_, by rw [List.take_left' rfl], by rw [List.take_left' rfl]; simp [reqClaim, ReqNames.kv, ReqNames.raft, Hrd]⟩
      rw [List.take_left' rfl, ← Hxl]
    have htk : (A ++ [m]).take (A.length + 1) = A ++ [m] := List.take_of_length_le (by simp)
    rw [htk]; iframe HleasePub
    isplitl
    · rw [← Hafter]
      iexact HpA
    unfold kvModel; rw [← Hafter]; iexact Hcert
  ihave #HT := HTrig $$ %id %(interface.mkOk (go.GoType.PointerType
    go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)
  ihave %Hot := entryRegd_none_key ρ.wait ρ.ids m ot rq id γf kid0 ⟨hdec, hid⟩ $$ Hreg Hcl0
  -- `Trigger`'s premise for the result, whoever triggers (#89 piece F)
  ihave HP : trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar) $$ [Hdel HRes HTr HMint HAu HGA HVA]
  · iunfold trigPre
    icases Hdel with (%Hwv | #Hg)
    · have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun _ => Hwv
      trig_on
    · cases ot with
      | some t => ileft; iexists t; iunfold waitGoneOpt at Hg; iexact Hg
      | none =>
        have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun h => absurd h (Hot rfl hdata)
        trig_on
  ns_run tail_anyG))

set_option hygiene false in
/-- `hook_pre` at the link `links` and the raw-map predicate `prs`: the entry's target `nops.nxT`, the close
`nops.close` of an entry that leaves the rest image alone (`HKr : keepsRestE m` in scope). -/
local macro "hook_preG" X:term:max hid:term:max bl:term:max hbl:term:max hnl:term:max hnc:term:max : tactic => `(tactic| (
  have hnoncmp : apply.dispatchKind rq ≠ .compaction := $hnc
  -- (2026-12-14, #92 7705547907) not a lease-primary entry: it leaves the claim (`hclE`)
  have hnlP : apply.dispatchKind rq ≠ .leasePrimary := $hnl
  have hclE : kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A :=
    kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; exact hnlP)
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  ihave Hhk := bkToks_srv (hloan := apply.cmpLoanRev_other true _ rq hnoncmp) (BLf := $bl) (hnl := fun _ => hnlP) (cl := kvClaim γr.kv A) (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) (c := x.chain) (rq := rq) (log := x.log) true E dB Hd
    (srvIds E (appliedTableM γr A).ids) $X
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [Hwt Hrt]
  · iframe Hwt Hrt
    simp only [↓reduceIte]
    isplitr
    · -- (I-R; D67 layer 4b, lead 9) the hook's run at the names' mode (`hookSpec_run`): at `γ.rd = true` the batch lock
      -- holder's read lent at the server's backend `dB` (`srvBeHooked`'s pins, the tie `srvBeTie`)
      ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
      · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
      iunfold srvBeHooked at HbhB
      icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
      obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
      have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
      subst Bh
      rw [HEP]
      iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) ($bl dB) HEnn
        (fun hr => ⟨hbn, hbP, hbt dB Hd, $hbl hr⟩))
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · rw [HEP]
      iapply (nops.close γ TM γr ρ.lw E k0 A m st ci b rt hiA hpre HKr $hid hclE
        (fun _ => skip_crev_nonCmp γr.kv A m rq hdec hnoncmp) hRow) $$ Hinv Hlp HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))

set_option hygiene false in
/-- `hook_preG` at a cluster save: the tokens `bkToksC`, the hook's run and the link's cluster close `cops.close` at
`PrB = prs` (`srvBeHooked_prB`). -/
local macro "hook_preC" : tactic => `(tactic| (
  icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
  -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
  ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
  imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
  ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
  · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
  ihave Hwt := srvWT_at E dB Hd $$ Hwt
  -- (D67 lead 24) the link's cluster save: `PrB` the installed write protocol (`srvBeHooked_prB`), the close the link's
  ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
  · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
  ihave %HPrB := srvBeHooked_prB $$ HbhB
  ihave #Hrl : srvRaftLogInv γr.raft $$ []
  · ihave #Hat' := Hat
    iunfold srvAtomicsM at Hat'
    icases Hat' with ⟨-, -, #Hkvi⟩
    ihave #Hkvi' : srvKVInvs E γr $$ []
    · iapply srvKVInvsM_true; iexact Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨-, -, #H, -⟩; iexact H
  iunfold srvBeHooked at HbhB
  icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
  obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
  have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
  subst Bh
  ihave Hhk : apply.bkToksC true E rq (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)))
    iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
      ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
    iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
    iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) apply.bkRd $$ [Hwt Hrt]
  · iunfold apply.bkToksC
    rw [Hd]
    iintro %B HT
    iunfold srvBkTie at HT
    icases HT with %hB
    subst B
    iframe Hwt Hrt
    isplitr
    · iunfold srvBkTie; ipureintro; rfl
    simp only [↓reduceIte]
    isplitr
    · rw [HEP]
      iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) (apply.bkRd dB) HEnn
        (fun hr => ⟨hbn, hbP, hbt dB Hd, rfl⟩))
      iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
    · iunfold apply.restWrCl
      simp only [HPrB, HEP]
      iapply (cops.close γ TM γr ρ.lw E k0 A m st ci b rt hiA hpre rq Htyp hdata hdec hkC hv dB f
        (srvIds E (appliedTableM γr A).ids) Hkc0 hRow)
      iframe Hinv Hlp Hrl HAm
  ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
  · iunfold apply.applyTok; iexact Hmr))



set_option hygiene false in
/-- The claim comparison rejects this revocation before authorization or a write.
The two writer links share the same result, waiter and deferred-index proof. -/
local macro "masked_on" MC:term:max UK:term:max : tactic => `(tactic| (
    -- (lease timing S5 stage B, ledger 2026-12-07) `dispatch` skips it (`ErrNotPrimary`, nothing changed,
    -- the fold masks it)
    imod kv_applied_step_on E γr A m x sa _ (kvEntryOn_len _ _ sa x _ m Hok Hlx)
      $$ Hkvi Hka HAm with ⟨%Hpe, Hka⟩
    -- the fold masks the entry: the model's state kept
    have hmask : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) (maskEntry γr.kv.c0 (kvClaim γr.kv A) m) =
        (sa, x.log, kvLeases γr.kv A) := by
      unfold maskEntry; rw [if_pos hrs]; exact kvEntryOn_noData _ _ _ _ rfl
    irevert Hka
    rw [hmask]
    iintro Hka
    obtain ⟨Hpe, Hdet, Hxch, Hch0, Hxcr⟩ := Hpe
    ihave #Hkvi' := Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨#HkI', -, #HrI', -, -, -, -, %Hrows', -⟩
    -- (auth-lease S3a rev 7) the entry at the environment's lease mode (`srvKVInvs`'s `lm = E.lm`)
    have hlmE : γr.kv.lm = E.lm := Hrows'.1
    have hpreE : γr.raft.pre = [] := Hrows'.2.1
    have Hpe : plainEntryOn E.lm m := by have h := Hpe; rw [hlmE] at h; exact h
    cap_facts
    imod (kvInvOn_keysA γr (A ++ [m])) $$ HkI' HrI' HAm with %HkeysA
    icases kvAppliedLOn_nx _ _ _ _ HkeysA $$ Hka with ⟨Hka, #Hkc⟩
    -- (d6 round (B) merge) the masked entry keeps the KV model (`skip_done_srv`'s identity fact)
    icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %HkS⟩
    have hidK : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
      unfold kvModel; rw [← HkS, ← Hxl]
    have hiA : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1 := by omega
    iunfold srvFieldsAtM at Hfv
    icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
      #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
    ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
    ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
    ihave #Pnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
    · iPkgInit
    ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
    · iPkgInit
    ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
    · iPkgInit
    ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    ihave #Palm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
    · iPkgInit
    ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
    · iPkgInit
    ihave #Phum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
    · iPkgInit
    ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
    · iPkgInit
    ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
    · iPkgInit
    ihave #Perrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    iunfold lessorOk at Hlok
    icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
    · -- the entry `i = p + 1`, above `ci`
      icases Hv3 with ⟨Happ, %Hv3, %Hcep⟩
      obtain ⟨hi, hlt, hce, hld⟩ := Hv3
      have hi0 : m.index ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
      have hv : uint.Z γr.kv.c0 < uint.Z m.index := of_decide_eq_true HkA.2.symm
      -- (C1's A2) the rights at the entry: kept, or (an `Authenticate`) its token's right minted
      ihave HtokA := srvTokRights_next γr.raft E _ m.index hce $$ Htok
      wp_auto
      wp_if_destruct
      · -- no data: not a skipped revocation (which has data)
        have hnil : m.data = [] := by
          apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
        exact absurd hnil hrs.2.1
      · -- data: the applier, in one critical section after the hook, or without writes
        iunfold isServerCI at Hsci
        icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
        have hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st := ⟨Hp, hi, hlt, hce, hld⟩
        have hdata : m.data ≠ [] := by
          intro h; apply Hif
          have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
          have h2 := Hdlen.2
          have h1' : (sint.Z d.len).toNat = 0 := h1.symm
          have h3 : sint.Z d.len = 0 := by omega
          word
        obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
        have hdec := hdecL.1
        iunfold srvApplyKVOn at HKV
        icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩, Hrdat⟩
        icombine Hw Hw' gives %Hweq
        subst Hweq
        -- (auth-lease S4 item 7b) the entry's window, its target the items of the model log after the entry
        imod (srvApplyKVW_push hPers hReach E _ HEo.2.2.1.2.1 HwOk ua x _
            (List.prefix_refl x.log)) $$ [HKV]
          with ⟨%wn, %Hwn, HKV⟩
        · iframe HsI HwTie HKV
          iintro %_ !>
          rw [HNx]; iexact Hkc
        obtain ⟨HEP, HEf, HEnn⟩ := HE
        -- the floor its proposer recorded with the entry's claim (and the committed log it is in)
        have he : entryWaitOk ρ E m = iprop((∀ (rq : apply.IRRModel) (id : w64),
              ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
                ∃ (γf : GName) (k : IdKey),
                  id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                  idRegdAt ρ.ids k id) ∗
              ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) := by
          unfold entryWaitOk; rw [ite_eq_left Htyp]
        ihave #Hewo' : iprop((∀ (rq : apply.IRRModel) (id : w64),
              ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
                ∃ (γf : GName) (k : IdKey),
                  id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                  idRegdAt ρ.ids k id) ∗
              ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) $$ []
        · rw [← he]; iexact Hewo
        icases Hewo' with ⟨#Hewc, %Lw, #HLw, %HmLw'⟩
        have HmLw := HmLw'.1
        ihave ⟨%γf, %kid0, #Hcl0, -⟩ := Hewc $$ %rq %id0 %(⟨hdata, hdec, hid⟩)
        ihave #Hgen' := Hgen
        iunfold srvGenAt at Hgen'
        icases Hgen' with ⟨%gidg, -, #Hidg⟩
        -- (R2c) by the claim's key: the incarnation's own claim, or another key's (another
        -- member's, or an earlier incarnation's): no waiter here, the empty floor
        ihave Hfl : iprop(|={⊤}=> ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
            (⌜kid0 = ρ.ids.key⌝ -∗ floorAt γf F)) $$ []
        · by_cases hpx : kid0 = ρ.ids.key
          · ihave #Hcl0o : idClaim ρ.ids id0 m.data γf $$ []
            · iunfold idClaim; rw [← hpx]; iexact Hcl0
            imod idClaim_fact ρ.ids gidg (srvFloorFact E) id0 m.data γf ⊤ (by simp)
              $$ Hidg Hcl0o with Hff
            icases Hff with >#Hff
            iunfold srvFloorFact at Hff
            iunfold srvFloorFacts at Hff
            icases Hff with ⟨%F, #HfF, #HcF⟩
            imodintro
            iexists F
            iunfold srvApi.kvLogLb
            iframe HcF
            iintro -
            iexact HfF
          · ihave HcF : iprop(|==> srvApi.kvLogLb E.γs ([] : mvcc.Log)) $$ []
            · iunfold srvApi.kvLogLb; iapply monoListLbOwn_nil
            imod HcF with #HcF
            imodintro
            iexists []
            iframe HcF
            iintro %hpx'
            exact absurd hpx' hpx
        imod Hfl with ⟨%F, #HcF, #HfFo⟩
        ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Papp
        icases Hai with ⟨-, -, #Hev⟩
        ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq, HEv⟩ := srvRestMB_open E γr A $$ HRS
        -- (lease timing S5 stage B, ledger 2026-12-07) the skipped claimed revocation: the latest-state triple, its
        -- certificate and window premises guarded by the claim (vacuous here), `.rejected .notPrimary`, nothing changed
        have hsk : apply.claimSkips (kvClaim γr.kv A) rq true :=
          (claimSkips_iff_revokeSkipped Htyp hdata hdec (decide_eq_true hv).symm).mpr hrs
        have hk : apply.dispatchKind rq = .leaseRevoke := hsk.2.1
        have hgr : revokePropOk E.lm rq := by
          rcases Hpe Htyp hdata rq hdec with ((hpL | hg | hr | hl | haGet) | ⟨hadm, -⟩) | hcp | hqr
          · rcases hpL with hp | ⟨-, -, -, hk' | ⟨hk', -⟩⟩
            · exact absurd hk (plainOrCmp_nonLease rq (Or.inl hp.1)).2
            · rw [hk'] at hk; cases hk
            · rw [hk'] at hk; cases hk
          · rw [hg.2.1] at hk; cases hk
          · exact hr
          · rw [hl.1] at hk; cases hk
          · rw [haGet.1] at hk; cases hk
          · exact (adminKindOk_nonRevoke rq hadm hk).elim
          · rw [hcp.1.1] at hk; cases hk
          · exact absurd hk (authQueryOk_other rq hqr).2.2.2.1
        have hr := hgr.2
        have hna : apply.needAdminPermission rq = false := hr.2.1
        have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inr (Or.inl hgr))
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonRevoke rq h hk,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hk (by decide))⟩)
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        ihave ⟨Hrv, Hrdb⟩ := revokeOwn_take E rq (Or.inl hpG) $$ [Hrdat]
        · iframe Hrdat HGI
        icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc,
          #Hasf, #Hlend, #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        have hUKat := ($UK) s E wn γa ua hM T
        ihave ⟨%stl', #Hasf', #HUK⟩ := hUKat $$ []
        · iframe #
        icombine Hasf Hasf' gives %Hst
        have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
        subst Hst'
        ihave ⟨HL, HLback⟩ := auth.ownFuT_lend stl γa hs $$ [Hfu Htie]
        · iframe Hfu Htie
        ihave HL : auth.latestResC stl (.on γa) T hs $$ [HL HT]
        · iunfold auth.latestResC; iframe HL; simp only [auth.authWHeldM]; iexact HT
        ihave #HcpW : apply.certPreVW true E x.chain rq x.log (fun oc => And (Not (apply.claimSkips (kvClaim γr.kv A) rq true))
            (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids)) oc)) $$ []
        · simp only [apply.certPreVW, ↓reduceIte]
          iunfold apply.certPreW
          iintro !> %oc %h
          exact absurd hsk h.2.1
        -- (d6 round (B) merge) the hook at the KV verdict: the skip keeps the model (`hidK`)
        ihave %hRow := haccess γ ci γr.raft.raft.cl TM ρ.lw _ $$ Hhook
        hook_pre_nonx $MC (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) (fun _ => hidK) apply.bkRd (fun _ => rfl) (by rw [hk]; decide)
        ihave HKV := applyKV_kvOwnPre true E wn ua x (srvIds E (appliedTableM γr A).ids)
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [HKV Hhk Hst Happ Hrtm Hbe HlhB HubB]
        · iframe HKV Hhk Hst Happ Hrtm Hbe HlhB HubB HcpT
          isplitr; · ipureintro; exact hpre
          iunfold apply.revokeTransfer
          iintro %h; exact absurd hsk h.2.2
        (try wp_auto)
        wp_apply Apply_kvSpecL_win (Ch := $MC) hK fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ (.quota .backend) (auth.latestResC stl (.on γa) T) hs _
            (kvClaim γr.kv A) (nsAt γr.kv A) $$ [Hclh Hlro HKV Htt HRD HFSE HSpT HRS HLt Hrv HL] as %ar %id
              ⟨Hclh, Hlro, Htt, Hrt, HRD, HFS, Hrv, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HRS, HVr, %Hstep0,
                HRes, -, HL, -, -, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe HUK Hwok' HRD He HKV Htt HcpW HFSE HSpT HRS HLt Hrv HL Hclh Hlro
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe HcF
          isplitr
          · ipureintro; exact ⟨hdecL, hid, hrq', HaOn ▸ hdk⟩
          ipureintro
          exact ⟨⟨fun _ hns _ => absurd hsk hns, Hwn.1⟩, by rw [HxchC, hAuthOn], by rw [hk]; rfl, fun _ _ hns => absurd hsk hns⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        obtain ⟨⟨sk, hout⟩, hx'⟩ := apply.applyStepCl_skip hsk Hstep0.1
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out := authTie_skip sa x.log _ rq out hsk
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hk]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hk (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        iunfold auth.latestResC at HL
        icases HL with ⟨HL, HT⟩
        simp only [auth.authWHeldM]
        ihave ⟨Hfu, Htie'⟩ := HLback $$ HL
        ihave HAR := Hcl $$ %hs %sa Hfu Htie' %Hhl HT Htp
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave HEv := srvEver_snoc E A m $$ HEv
        ihave Hrdat := Hrdb $$ Hrv
        -- the auth-on table kept: the fold masks the entry (`appliedTableM_true_snoc`, `maskEntry`)
        have hTs : appliedTableM γr (A ++ [m]) = appliedTableM γr A := by
          rw [appliedTableM_true_snoc, hpreE, List.nil_append]
          unfold maskEntry
          rw [if_pos hrs, capEntry_dataNil _ _ { m with data := [] } rfl, kvEntryOn_noData _ _ _ _ rfl,
            appliedTableM_true_eq, hpreE, List.nil_append]
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
        · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
              srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl, hTs]
          subst hout
          iapply srvRestT_applySkip E γr A m rq sk f _ Htyp hdata hdec HkA.2 hgr Hfb
          iframe HGI HRq HLt HRS HEv
        ihave HAu := authnArM_of_ne (GF := GF) true E ar rq out (by rw [hk]; decide)
        ihave HGA0 := grantArM_not_grantW E ar rq out (by rw [hk]; decide)
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h (by rw [hk]; decide)) $$ HVr
        -- `tail_on` at the kept state (`x' = x`, the auth state `sa`, the table `kvLeases γr.kv A`)
        ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            unbumpWit ρ.lw ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout]
        · ihave Hout := cPost_true_orPre _ _ _ $$ Hout
          icases Hout with (⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩ | ⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩)
          · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; left; rfl
          · -- the skip keeps the model (the fold masks it, `hidK`)
            imod nops.skip γ st m.index γr ρ.lw E k0 A m Hp hi hlt hiA.symm hpreE hrs hidK
              ⟨skip_crev_nonCmp γr.kv A m rq hdec (by rw [hk]; decide),
                kvClaim_snoc_nonLP γr.kv A m (fun rq' hd' => by rw [hdec] at hd'; cases hd'; rw [hk]; decide)⟩
              $$ Hinv Hlp HAm Hst with Hst
            imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; right; rfl
        imod Hj with ⟨%st1, Hst, Happ, Hrtm, Hbe, Hlh, Hub, %hst1⟩
        ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
        ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
        ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub Hq
        iunfold apply.applyTok at Htt
        irename Htt => Hmr
        imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, #Hcert, #Hcx', #Hrcx', %Hwf'⟩
        have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
        have Hwfl : mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63 := by
          obtain ⟨_, hr, h⟩ := Hwf'; exact ⟨(mvcc.api.reach_logWf _ hr).1, h⟩
        imod revAuth_step E x.log x'.log (applyStepCl_grow Hstep0.1) Hlen ⊤ $$ HRA with ⟨HRA, HMint⟩
        ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) (sa, x'.log, kvLeases γr.kv A) $$ [Hka]
        · rw [hx']; iexact Hka
        ihave ⟨Hka, -, %Hafter⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
        ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x' sa _ m.index hiA (by rw [hx']; exact Hxch.trans (HchNA rq hdec (by rw [hk]; decide)).symm)
          (by rw [hx']; exact crevOf_skipOn γr.kv A m rq x Htyp hdata hdec (decide_eq_true hv) hk Hxch Hxcr) $$ Hka
        imod srvAuthApplyResB_publish s ua E γa sa hM $$ Hb HAR with ⟨HAR, #HpA⟩
        ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
        · iunfold srvRestM
          rw [srvClaimM_snoc_req γr A m rq Htyp hdata hdec hv, srvClaimM_true]
          iframe HRS Hclh Htag
        icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
        · iframe HRS HAm
        imod applied_predepositM s E γr v m.index x.log x'.log Hvi
          (applyStepCl_prefix _ rq true x x' out Hstep0.1) (srvClaimM γr (A ++ [m])) $$ Hainv Hao HLv HkL Hcq Hnf
          with ⟨Hpre, Hcq⟩
        ihave HRS := HRSw $$ Hcq
        imod srvApplyKVW_leasePublished E γr (A ++ [m]) hpreE $$ [HKV HRS HAm] with ⟨HKV, HRS, #HleasePub⟩
        · iframe HKV HRS HAm
        icases srvAppliedPre_log γr v m.index x'.log $$ Hpre with ⟨Hpre, #HLpre⟩
        ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
            srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) $MC ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
            entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
            kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
            $$ [HKV Hua Hbo HRD HRA HAR Hrdat Hpre Hka HRS]
        · iexists x', out, sa
          iframe Hpre Hka HRS
          isplitl
          · repack
          isplitr
          · ipureintro; unfold entryStep; rw [ite_eq_right hdata]
            exact ⟨rq, id0, hdec, hid, Hstep0.1⟩
          iunfold entryDelivered
          icases Hdel with (%Hwv | #Hg)
          · ileft; ipureintro; right; exact Hwv
          · iright; iexists rq, id0; iframe Hg; ipureintro; exact ⟨hdec, hid⟩
        (try wp_auto)
        wp_if_destruct
        · (try wp_auto)
          tail_anyG
        iunfold apply.resultErrOk at Har
        icases Har with (%Hnull | ⟨%err, #Herr, #HerrIs⟩)
        · exact absurd Hnull Hif
        have Har0 : ar ≠ null := Hif
        ihave HGA := HGA0 $$ %Har0
        ihave HVA := HVA0 $$ %Har0
        ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Perrs
        icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
        have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
          noSpaceTie_of_not_refused _ rq out (apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hk)))
        ns_test $MC
        iunfold waitInvM at Hwok
        icases Hwok with ⟨⟨%RD0, Hwok⟩, #Hwn⟩
        iunfold isWait at Hwok
        icases Hwok with ⟨%wi, %Hwi, -, #HTrig, -⟩
        subst Hid
        -- the entry at its position after the applied raft log `A`, whose mode-`on` model is the
        -- auth state and the log the entry met
        ihave #Hcl0a : idClaimAny ρ.ids id m.data γf $$ []
        · iunfold idClaimAny; iexists kid0; iexact Hcl0
        ihave #HeW : iprop(entryWitOn E ρ rq x.log sa (kvLeases γr.kv A) (kvAlarms γr.kv.c0 A) (kvClaim γr.kv A)) $$ []
        · iunfold entryWitOn
          iexists A ++ [m], A.length, m, id, γf
          simp only [ReqNames.raft, ReqNames.kv, Hrd]
          iframe HAm Hcl0a
          isplitr
          · ipureintro
            refine ⟨by simp, Htyp, hdec, hid, ?_, by rw [List.take_left' rfl], by rw [List.take_left' rfl]; simp [reqClaim, ReqNames.kv, ReqNames.raft, Hrd]⟩
            rw [List.take_left' rfl, ← Hxl]
          have htk : (A ++ [m]).take (A.length + 1) = A ++ [m] := List.take_of_length_le (by simp)
          rw [htk]; iframe HleasePub
          isplitl
          · rw [← Hafter]
            iexact HpA
          unfold kvModel; rw [← Hafter]; iexact Hcert
        ihave #HT := HTrig $$ %id %(interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)
        ihave %Hot := entryRegd_none_key ρ.wait ρ.ids m ot rq id γf kid0 ⟨hdec, hid⟩ $$ Hreg Hcl0
        -- `Trigger`'s premise for the result, whoever triggers (#89 piece F)
        ihave HP : trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar) $$ [Hdel HRes HTr HMint HAu HGA HVA]
        · iunfold trigPre
          icases Hdel with (%Hwv | #Hg)
          · have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun _ => Hwv
            trig_on
          · cases ot with
            | some t => ileft; iexists t; iunfold waitGoneOpt at Hg; iexact Hg
            | none =>
              have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun h => absurd h (Hot rfl hdata)
              trig_on
        ns_run tail_anyG))

set_option hygiene false in
/-- **An alarm request's arm** (#89): the KV and auth states kept, the alarm bucket written in the hook's critical section,
the chain the log's after it (`alarm_after`). The caller supplies `Apply`'s triple, its `ccOk`, the hook's preparation and
the tail. -/
local macro "apply_alarm" apl:term:max cck:term:max prep:tactic finish:tactic : tactic => `(tactic| (
  have hl := hget
  have hna : apply.needAdminPermission rq = false := hl.2.1
  have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hl.1]; rfl
  have hnG : apply.dispatchKind rq ≠ .leaseGrant := by rw [hl.1]; decide
  icases HtokA with ⟨Htok, -⟩
  have hrq' : apply.rqOk E.lm x.log rq :=
    hrq.resolve_right (not_or.2 ⟨fun h => by unfold apply.adminKindOk at h; rw [hl.1] at h; exact h,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hl.1 (by decide))⟩)
  -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
  ihave HFSE : E.FS $$ [HFS]
  · rw [HEo.1]; iexact HFS
  ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
      applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
        uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
  · iunfold apply.ciSplit
    iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
    iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
    iframe Hst' Hbe' Hrtm'
    isplitr
    · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
    iintro ⟨Hst', Hbe', Hrtm'⟩
    iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
    ipureintro; exact Hf'
  ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
      ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
        m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
        uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
  · simp only [↓reduceIte]; iexact HSp
  have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m =
      (sa, x.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) :=
    kvEntryOn_alarmGet _ _ _ m rq hdec hl
  $prep
  ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
  · simp only [apply.certPreV, ↓reduceIte]
    iapply kv_certPre_alarmGetOn E γr.raft γr.kv HNx x.chain rq x.log hl
    have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
    iapply nxPair_withEq E _ _ hl0 $$ HnxE
    irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
  (try wp_auto)
  ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
  have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
    hdata hdec
  ihave Hrv : apply.revokeOwn E rq $$ []
  · rw [apply.revokeOwn_nonRevoke E rq (by rw [hl.1]; decide)]; itrivial
  have HalB : (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk.lookup go!"alarm" =
      some (alarmBk (kvAlarms γr.kv.c0 A)) := by
    rw [restLeasesWith_lookup_other f _ _ go!"alarm" (by decide), restModelAt_alarm, hpreE, List.nil_append]
  ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPreN E A rq hnG $$ HEv
  ihave #Hgpq := srvGrantIf_perm E rq (fun h => absurd h hnG) $$ HGI
  ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (by rw [hl.1]; decide)
  ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
  ihave #HGf := apply.v3Gate true _ $$ HGf
  ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
  ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
  ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
  · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by rw [hl.1]; decide)]; itrivial
  ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
  · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by rw [hl.1]; decide)]; itrivial
  wp_apply ($apl) fv.lg e m ua fv.w true E wn
      iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
        ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
          uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
      (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
      _ _ U (kvClaim γr.kv A) $cck $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
        ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr,
          %Hstep0, HRes, -, #Hdel⟩
  · simp only [↓reduceIte]
    iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
    isplitr
    · iunfold entryRegd at Hreg
      ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
      iexact Hr1
    isplitr
    · iexact Hlgnn
    iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
    iframe Hcpq
    ipureintro
    exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
      fun _ => apply.cmpAdmit_nonCmp _ _ (by rw [hl.1]; decide),
            apply.dispatchModeOk_nonKV (by rw [hl.1]; rfl) (by rw [hl.1]; decide),
      apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_of _ _ _ _ (kvAlarms_nodup _ _) HalB⟩,
      ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
        rw [backendStep_keep rq x.log oc (by rw [hl.1]; rfl) (by rw [hl.1]; decide) hb, hkeepM]), Hwn.1⟩⟩
  ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
  have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hl.1]; decide))
  have HchAt := Hstep0.2.1
  replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
  have hkeep := alarm_after γr.kv A m rq _ x x' out Hch0 Htyp hdata hdec hl hv HnsO HalB Hxch Hstep0.1 HchAt
  have HcNext := hkeep.2
  have hmod : (sa, x'.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) =
      kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
    rw [hkeepM, hkeep.1]
  have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
    authTie_nonAuthKV sa x.log _ rq out (by rw [hl.1]; rfl)
  ihave #HpR : putRejTie ar rq sa out $$ []
  · iapply (putRejTie_nonPut ar rq sa out (by rw [hl.1]; decide))
  ihave #HqA : apply.authQueryAr ar rq sa out $$ []
  · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hl.1 (by decide)))
  ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
  · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
  ihave HFS : srvFS s $$ [HFS]
  · rw [← HEo.1]; iexact HFS
  ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by rw [hl.1]; decide) $$ [HLt HRS]
  · iframe HLt HRS
  ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (fun h => absurd h hnG) HUok
    $$ HEv
  ihave ⟨HGr, HRes, #Hgrq⟩ := grantReqA_of_res E rq true x.log ar out $$ [HGr HRes]
  · iframe HGr HRes
  have hTt : appliedTableM γr (A ++ [m]) =
      dispatchTable x.chain rq true (appliedTableM γr A) := by
    rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hl.1]; decide)) HxchP Hch0,
      kvEntryOn_alarmGet _ _ _ m rq hdec hl]
    simp only
    rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
  ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
  · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
        srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
    iapply srvRestT_applyG E γr A m rq true x x' out f _ _ Htyp hdata hdec HkA.2 hTt
      (by rw [hl.1]; decide) (fun h => by rw [hl.1] at h; cases h) (fun r => restOut_alarmGet rq true x x' out r hl Hstep0.1)
      Hstep0.1 Hfb
    iframe HGI HRq Hgrq HLt HRS HEv
    ipureintro; exact Hgo
  ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plea
  ihave HAu := authnArM_of_ne (GF := GF) true E ar rq out (by rw [hl.1]; decide)
  ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
  ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun _ => ⟨kvAlarms_nodup _ _, HalB, HnsO⟩) $$ HVr
  $finish))

/-- An admitted auth query is of no kind that writes the KV log or takes its floor. -/
theorem authQueryOk_kinds (rq : apply.IRRModel) (h : apply.authQueryOk rq) :
    apply.isKVKind (apply.dispatchKind rq) = false ∧ apply.isFloorKind (apply.dispatchKind rq) = false ∧
      apply.dispatchKind rq ≠ .authenticate ∧ apply.dispatchKind rq ≠ .put ∧
      authOffKind (apply.dispatchKind rq) = true ∧
      rq.clusterVersionSet = none ∧ rq.clusterMemberAttrSet = none := by
  have h := h.1
  have hc : rq.clusterVersionSet = none ∧ rq.clusterMemberAttrSet = none := by
    unfold apply.authQueryOf apply.dispatchKind at h
    constructor
    · cases hc : rq.clusterVersionSet with
      | none => rfl
      | some _ => simp [hc] at h
    · cases hc : rq.clusterMemberAttrSet with
      | none => rfl
      | some _ => cases hc' : rq.clusterVersionSet <;> simp [hc, hc'] at h
  unfold apply.authQueryOf at h
  refine ⟨?_, ?_, ?_, ?_, ?_, hc⟩ <;>
    (cases hk : apply.dispatchKind rq <;> rw [hk] at h <;>
      first | (simp at h; done) | rfl | (intro h'; cases h'))

/-- **The rest buckets at an auth query's entry**: as they were (as `srvRestM_admin`). -/
theorem srvRestM_query (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hq : apply.authQueryOk rq) :
    srvRestMB E γr k0 A ⊢ srvRestMB E γr k0 (A ++ [m]) := by
  have hk := authQueryOk_kinds rq hq
  have ho := authQueryOk_other rq hq
  iintro H
  ihave ⟨H, HU⟩ := (srvRestMB_eq_at E γr A).1 $$ H
  iapply srvRestMB_snoc E γr A m (appliedTableM_nonLease γr A m rq ht hd hdec ho.2.2.1 ho.2.2.2.1)
  rw [restEntry_normal _ _ rq _ ht hd hdec, apply.restAfter_other rq _ _ hk.2.2.2.2.2.1 hk.2.2.2.2.2.2 (authQueryOk_nonAlarm rq hq)]
  iframe H HU

/-- `queryEntryOn.spec` at the apply thread's lessor window `wn`, as `adminEntryOn_win`. -/
theorem queryEntryOn_win (h : queryEntryOn.spec (GF := GF) (hG := hG)) :
    ∀ (AG : mvcc.KBReal → Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState) (TL : List w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
    E.authMode = .on γa →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        apply.uberQueryC ua { E with win := wn } Ch (auth.tieRes stl (.on γa)) (adminWC stl bel γa iprop(True) E.f T iprop(True))
          (auth.latestResC stl (.on γa) T) AG BLq ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        apply.bkToks v3 E Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl BLf ∗ Pre ∗
        apply.applyKV { E with win := wn } Ch ua x ∗ apply.applyTok E ∗
        ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.authQueryOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (v3 = true → ∀ q, apply.authQueryOf rq = some q → apply.authQueryLocks q →
            BLf = BLq ∧ ∀ B, E.BkTie B ⊢ ⌜AG B⌝)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn)⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
          ⌜apply.applyStep rq v3 x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
          apply.applyResultIs rq v3 x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
          apply.adminRejErr ar out ∗
          E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
          auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗
          apply.cPost v3 Pre Post True ∗
          (if v3 then iprop(apply.authQueryAr ar rq st out ∗ adminTieAr ar rq st st out) else iprop(True)) }} :=
  fun AG BLq lg e m ua w v3 E wn Ch Pre Q Post x rq id RD K G ot γa stl bel T st rs hs TL BLf cl hM =>
    h AG BLq lg e m ua w v3 { E with win := wn } Ch Pre Q Post x rq id RD K G ot γa stl bel T st rs hs TL BLf cl hM

set_option hygiene false in
/-- The auth row opened for a query, with the applier's contract, at the plain writer. -/
local macro "query_open" ch:term:max : tactic => `(tactic| (
  icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
    #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
  ihave #HUA := srvUberBase_query_win s ua E wn $ch γa stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
  · iframe Hb Hasf Hwbc
    iexact Hsteps))

set_option hygiene false in
/-- `query_open` at the installed writer (gate "the backend is the installed one", lent its real read): the row opened
by `srvAuthApplyResB_installed`, the store's reads at the backend's own predicate (`srvUberBase_queryInstalled`). -/
local macro "query_openG" ch:term:max : tactic => `(tactic| (
  icases srvAuthApplyResB_installed s E γa sa hM $$ HAR with ⟨%stl, %d, %T, %hs, %Hda, #Hasf, #Hlend, #HinsQ, Hfu, Htie,
    %Hhl, HT, Htp, Hcl⟩
  ihave ⟨HKV, #HplQ⟩ := applyKV_hookRO { E with win := wn } ua x d Hda $$ HKV
  ihave #HbhQ : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
  · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
  ihave ⟨%Wm, #HbkQ⟩ := srvBeHooked_backend d Hda $$ HbhQ
  ihave #HUA := srvUberBase_queryInstalled_win hQL s ua E wn $ch γa stl T d Wm _ (G := E.adminGate) hM Hda $$ []
  · iframe Hb Hasf HinsQ HbkQ HplQ
    iPkgInit))

set_option hygiene false in
/-- **An auth query's arm** (#102 item 5), above the start (`v3` true): `apply.Apply` through the auth layer, the KV and
auth state kept (`kvEntryOn_query`), the answer handed to the waiter (`authQueryAr`). `hook` takes the hook's
token (`hook_pre` or `hook_preG`) at the read `bl` it lends, `opn` opens the auth row and gives the applier's contract
at the gate `ag` and the same read (`query_open` or `query_openG`), `finish` is the arm's tail. -/
local macro "query_arm" ch:term:max ag:term:max bl:term:max bel:term:max hgt:term:max hook:tactic ";" opn:tactic "=>" fin:tactic : tactic => `(tactic| (
  icases HtokA with ⟨Htok, -⟩
  have hoth := authQueryOk_other rq hqr
  have hknd := authQueryOk_kinds rq hqr
  have HnaK := authQueryOk_nonAlarm rq hqr
  have HchA := HchNA rq hdec HnaK
  have hq3 := kvEntryOn_query γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq hdec hqr
  have hidA : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := hidE (by rw [hq3])
  $hook
  $opn
  (try wp_auto)
  wp_apply queryEntryOn_win (hQ) $ag $bl fv.lg e m ua fv.w true E wn $ch
      iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
        ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
          uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
      □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
      iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
        ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
      iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
        applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
      (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot γa stl
      $bel T sa _ hs (srvIds E (appliedTableM γr A).ids) $bl _ hM $$ [Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD Hfu Htie HT Htp HRS Hlc Hawt Hhk]
      as %ar %id ⟨HRD, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, %Hstep0, HRes, #Hdel, -,
        HRS, HT, Htp, Hfu, Htie, Hout, HQT⟩
  · (try simp only [↓reduceIte])
    iframe HUA Hwok' HRD He HKV Htt HT Htp Hlend HRS Hlc Hawt Hhk
    isplitr
    · iunfold entryRegd at Hreg
      ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
      iexact Hr1
    isplitr
    · iexact Hlgnn
    iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
    isplitr
    · ipureintro; exact hpre
    isplitr
    · ipureintro; exact ⟨hdecL, hid, hqr, HaOn ▸ hdk, Hrb, fun _ q hq hl => ⟨by first | rfl | trivial, ($hgt : ∀ q, apply.authQueryOf rq = some q → apply.authQueryLocks q → _) q hq hl⟩⟩
    isplitr
    · ipureintro; exact Hchd
    iframe Hfu Htie; ipureintro; exact Hhl
  (try isimp only [↓reduceIte] at HQT)
  icases HQT with ⟨#HqA, #HtA0⟩
  ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
  obtain ⟨Hstep, hl', hc'⟩ := Hstep0
  have Hstep0 : apply.applyStep rq true x x' out ∧ apply.applyFloorOk rq true F x.log out :=
    ⟨Hstep, applyFloorOk_nonFloor rq true F x.log out hknd.2.1⟩
  have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := apply.not_claimSkips_kind hoth.2.2.2.1
  have hmod : (sa, x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
    rw [hq3, hl']
  have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
    authTie_nonAuthKV sa x.log _ rq out hoth.2.2.2.2.2
  ihave #HpR : putRejTie ar rq sa out $$ []
  · iapply (putRejTie_nonPut ar rq sa out hknd.2.2.2.1)
  ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
  · rw [authQueryOk_next rq hqr sa]; iexact HtA0
  ihave HAR := Hcl $$ %hs %sa Hfu Htie %Hhl HT Htp
  ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HRS HLt HEv]
  · iapply srvRestM_query E γr A m rq Htyp hdata hdec hqr; iapply srvRestMB_close; iframe HLt HGI HRq HEv; iexists f; iframe HRS; ipureintro; exact Hfb
  ihave HAu := authnArM_of_ne true E ar rq out hknd.2.2.1
  ihave HGA0 := grantArM_not_grantW E ar rq out hoth.2.2.1
  ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out hoth.2.2.2.1 HnaK
  ihave Hclh : apply.claimHalf E (apply.claimNext (kvClaim γr.kv A) rq true) $$ [Hclh]
  · rw [apply.claimNext_other hoth.2.2.2.2.1]; iexact Hclh
  $fin))

set_option hygiene false in
/-- **An auth query's arm at a replay** (`v3` false): checked at most, nothing dispatched, nothing written. -/
local macro "query_replay" ch:term:max : tactic => `(tactic| (
  have hoth := authQueryOk_other rq hqr
  have hknd := authQueryOk_kinds rq hqr
  icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
    #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
  ihave #HUA := srvUberBase_query_win s ua E wn $ch γa stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
  · iframe Hb Hasf Hwbc
    iexact Hsteps
  iapply wp_fupd
  (try wp_auto)
  wp_apply queryEntryOn_win (hQ) (fun _ => E.adminGate) apply.noRd fv.lg e m ua fv.w false E wn $ch iprop(True) iprop(True) iprop(True) x rq id0 RD
    (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) none γa stl
    bel T sa _ hs (srvIds E (appliedTableM γr A₀).ids) apply.bkRd _ hM $$ [HKV Htk Htt HRD Hfu Htie HT Htp HRS Hlc Hawt]
    as %ar %id ⟨HRD, Htt, Hrt, #Har, -, %Hid, %x', %out, HKV, %Hstep0, -, -, -, HRS, HT,
      Htp, Hfu, Htie, -, -⟩
  · simp only [↓reduceIte, Bool.false_eq_true]
    iframe HUA Hwok' HRD He HKV Htk Htt HT Htp Hlend HRS Hlc Hawt
    isplitr
    · simp only [waitRegdOpt]; itrivial
    isplitr
    · iexact Hlgnn
    isplitr
    · ipureintro; exact ⟨hdecL, hid, hqr, HaOn ▸ hdk, Hrb, (fun h => nomatch h)⟩
    isplitr
    · ipureintro; exact Hch
    iframe Hfu Htie; ipureintro; exact Hhl
  ihave HKV := srvApplyKVW_of E wn ua x' Hwn $$ HKV
  obtain ⟨Hstep, -, -⟩ := Hstep0
  ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
  ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
  ihave Hbo := Hbo $$ HplB Hrt HlhB0 HubB0 Hq
  iunfold apply.applyTok at Htt
  irename Htt => Hmr
  ihave HAR := Hcl $$ %hs %sa Hfu Htie %Hhl HT Htp
  have hR : restEntryV2 m r = r := by
    rw [restEntryV2_req m rq r Htyp hdata hdec, apply.restAfter_other rq _ _ hknd.2.2.2.2.2.1 hknd.2.2.2.2.2.2 (authQueryOk_nonAlarm rq hqr)]
  ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS HLt HEv Hclh Htag]
  · rw [hR]
    iunfold srvRestRpM
    iframe Hclh Htag
    iapply (srvRestRpMB_eq_at E γr A₀ _).2
    isplitl [HRS HLt]
    · iapply (srvRestAt_open E _ _).2
      iexists f
      iframe HRS HLt HGI HRq
      ipureintro; exact Hfb
    iunfold srvEver; iexists U; iframe HEv; ipureintro; exact HUok
  ihave HFS : E.FS $$ [HFS]
  · rw [HEo.1]; iexact HFS
  tailR))

set_option maxHeartbeats 3200000 in
theorem EtcdServer.applyEntryNormal.wp_proofOn [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hN : notify.Notifier.Notify.spec (GF := GF) (hG := hG))
    (hL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hE : config.ServerConfig.ElectionTimeout.spec (GF := GF) (hG := hG))
    (hA0 : apply.Apply.spec (GF := GF) (hG := hG))
    (hUb : apply.uberApplier.Apply.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZI : zap.Int64.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hQ : queryEntryOn.spec (GF := GF) (hG := hG)) (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7705547907) the data family's claim-write law, for the lease-primary close (`lpCl_link`)
    (hTMc : ∀ cl, tmClaimLaw (GF := GF) (TMsc cl) := by exact fun cl => metaTMR_claimLaw cl) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) (qo := qo) (CIPc := CIPc) (Tripc := Tripc) (HkS := HkSp) (TMsc := TMsc) (TMsch := TMsch) := by
  have hA := apply.Apply.spec_rec hA0 hUb
  have hK := apply.Apply.wp_kvL hA0
  have hAd := apply_admin_entry_on (apply.Apply.wp_adminL hA0)
  have hGI := wp_entryAt_GetIndex hGI
  have hGT := wp_entryAt_GetTerm hGT
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt0 hbt
  cases v3
  · -- (R2d'a, Q23 (a)) a replay: v2-only, the rest buckets at the backend's log
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨Hrtm, #Hsup, #Hsrv, #Hewo, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, #Hcm, HRS, #HA0, %HmA,
      %Hpo⟩
    obtain ⟨Hp, Hok, Htyp, Hci, Hrb, Hxch, Hmem⟩ := Hpo
    have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
    wp_apply wp_with_defer as %defer defer
    ihave #HsrvL := Hsrv
    iunfold isServerM at Hsrv
    icases Hsrv with ⟨%Hrd, #Hsci, -, ⟨%fv, #Hfv⟩, #Hat, #Hgen, -⟩
    ihave #Hat' := Hat
    iunfold srvAtomicsM at Hat'
    icases Hat' with ⟨-, -, #Hkvi⟩
    ihave #Huon := srvKVInvsM_uberOn _ _ _ $$ Hkvi
    ihave #Hkvi : srvKVInvs E γr $$ []
    · iapply srvKVInvsM_true; iexact Hkvi
    ihave #Hkvi' := Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨#HkI, -, #HrI, #Htie0, #HsI, %Hktie, %HNx, %Hrows, -, %Hgate⟩
    have HwOk := Hktie.1
    have ⟨hNxP, hNxT, hCpP, hCpT⟩ := HwOk
    -- the committed entry's shape (the KV invariant's, `kv_log_plain_on`)
    imod kv_log_plain_on γr.raft γr.kv A₀ $$ HkI HrI HA0 with %Hpc0
    -- (D11 (β′), ledger amendment 2) no admin entry with auth off (lemma (i)), for the admin gate
    imod kv_log_noAdmin_off γr.raft γr.kv A₀ $$ HkI HrI HA0 with %Hoff0
    have Hna0 := fun hau m hm ht hd rq hdec => authOffKind_admin (Hoff0 hau m hm ht hd rq hdec)
    -- (auth-lease S3a rev 7) the entry at the environment's lease mode (`srvKVInvs`'s `lm = E.lm`)
    have Hpe : plainEntryOn E.lm m := by
      obtain ⟨hlmE, -⟩ := Hrows; have h := Hpc0.1 m HmA; rw [hlmE] at h; exact h
    -- (#89 P3, G-T5) the start chain, or the capped one over it
    have Hch : x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn) := by
      have h := Hxch; rw [Hpc0.2.2] at h; rw [hAuthOn]; exact h
    imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait x sa (srvBeOwnLent s E ρ.lw) $$ Hkvi HKV with
      ⟨HKV, #Hcx, -, -, %Hwf⟩
    icases srvApplyKVOn_authOn s E ρ.wait x sa (srvBeOwnLent s E ρ.lw) $$ HKV with ⟨HKV, %HaOn⟩
    iunfold srvFieldsAtM at Hfv
    icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
      #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
    ihave %hplain : ⌜E.PrB = (fun _ _ => iprop(True))⌝ $$ []
    · icases Halm with ⟨-, #Hbh, -⟩
      iapply srvBeHooked_prB $$ Hbh
    have hlegacy : γr.kv.au = true → E.adminGate := by
      have h := srvEnvOk_legacy HEo hplain
      simp only [ReqNames.kv, Hrd] at h
      exact h
    have Hgate : E.adminGate = (γr.kv.au = true) := propext ⟨Hgate, fun ha => hlegacy ha⟩
    ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
    ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
    ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
    · iPkgInit
    iunfold lessorOk at Hlok
    icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
    wp_auto
    wp_if_destruct
    · -- no data: the first commit's notice, the lessor's promotion at a leader
      have hnil : m.data = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
      ihave HKV : iprop(∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa (srvBeOwnLent s E ρ.lw) ∗
          ⌜entryStep (W64 0) m false x x' out⌝) $$ [HKV]
      · iexists x, apply.ApplyOut.skipped
        iframe HKV
        ipureintro; unfold entryStep; rw [ite_eq_left hnil]; exact ⟨rfl, rfl⟩
      ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS]
      · rw [restEntryV2_nodata m r Htyp hnil]; iexact HRS
      wp_apply hN fv.firstCommit
      · iexact Hnot
      (try wp_auto)
      iapply HΦ
      iframe Hbe Hrtm Hst Hlr Hgr Hmr HFS HKV HRS
    · -- data: the applier, v2-only
      have hdata : m.data ≠ [] := by
        intro h; apply Hif
        have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
        have h2 := Hdlen.2
        have h1' : (sint.Z d.len).toNat = 0 := h1.symm
        have h3 : sint.Z d.len = 0 := by omega
        word
      obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
      have hdec := hdecL.1
      iunfold srvApplyKVOn at HKV
      icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩,
        Hrdat⟩
      icombine Hw Hw' gives %Hweq
      subst Hweq
      iunfold srvApplyKVW at HKV
      icases HKV with ⟨%wn, %Hwn, HKV⟩
      -- the rest buckets at the backend's table: `apply.Apply`'s image, half and ids
      iunfold srvRestRpM at HRS
      icases HRS with ⟨HRS, Hclh, Htag⟩
      ihave ⟨HRS, HEv⟩ := (srvRestRpMB_eq_at E γr A₀ r).1 $$ HRS
      ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq⟩ := (srvRestAt_open E _ _).1 $$ HRS
      ihave ⟨%U, HEv, %HUok⟩ := srvEver_open E A₀ $$ HEv
      -- (strict M1) the tie's backend's tokens, the thread's token
      icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, HplB, Hrt, HlhB0, HubB0, Hq, Hbo⟩
      -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
      ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
      ihave Hwt := srvWT_at E dB Hd $$ Hwt
      ihave Htk := bkToks_srv (hloan := by simp [apply.cmpLoanRev]) (BLf := apply.bkRd) (hnl := fun h => by cases h) (cl := srvClaimM γr A₀) (Ch := srvApi.srvChan γ ρ.lw) (c := x.chain) (rq := rq) (log := x.log) false E dB Hd (srvIds E (appliedTableM γr A₀).ids) (fun _ => True) iprop(True) iprop(True) iprop(True)
        $$ [Hwt Hrt]
      · iframe Hwt Hrt; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
      · iunfold apply.applyTok; iexact Hmr
      -- (N3 3a-ii) a compaction (in the compaction mode) joins the generic arm (`plainOrCmpG_of_cmpOn`)
      have hgen : (((plainOrCmpG E.lm rq ∨ kvCover rq) ∨ alarmPropOk rq) ∧ ¬ apply.adminKindOk rq) ∨
          (apply.adminKindOk rq ∧ apply.noSideEffect rq = false) ∨ apply.authQueryOk rq := by
        rcases Hpe Htyp hdata rq hdec with (hpl0 | hadm) | hcp | hqr
        · exact Or.inl (plainOrCmpG_of_entryOn E.lm rq hpl0)
        · exact Or.inr (Or.inl hadm)
        · exact Or.inl ⟨Or.inl (plainOrCmpG_of_cmpOn E.lm rq hcp).1, (plainOrCmpG_of_cmpOn E.lm rq hcp).2⟩
        · exact Or.inr (Or.inr hqr)
      rcases hgen with ⟨hpl, hnadm⟩ | ⟨hadm, hns⟩ | hqr
      · -- a plain request, a grant, a revocation or a compaction: `apply.Apply`, nothing written
        have hrq' : apply.rqOk E.lm x.log rq := hrq.resolve_right (not_or.2 ⟨hnadm, not_authQueryOk_of_none (authQueryOf_none_of_plainG E.lm rq hpl)⟩)
        ihave #Hcp : apply.certPreV false E x.chain rq x.log $$ []
        · simp only [apply.certPreV, Bool.false_eq_true, ↓reduceIte]; itrivial
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave HSpF : iprop(if false = true then apply.ciSplit E iprop(True) else iprop(True)) $$ []
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        ihave #HGf : iprop(□ (⌜false = true⌝ → apply.grantFresh E rq U)) $$ []
        · iintro !> %h; cases h
        ihave #Hgpq : iprop(□ (⌜false = true⌝ → apply.grantPermRq E rq)) $$ []
        · iintro !> %h; cases h
        ihave #Hcpq : iprop(□ (⌜false = true⌝ → apply.cmpPermRq E rq)) $$ []
        · iintro !> %h; cases h
        iapply wp_fupd
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr : apply.restReqOk false rq r := by
          refine ⟨?_, fun _ hk => ?_⟩
          rotate_left
          · obtain ⟨v, hv⟩ := apply.clusterVersionSet_of_kind hk
            exact Hmem.2 hdata rq v hdec hv
          intro hk a ha'
          have hin := ((Hat Htyp hdata rq hdec) hk) a ha'
          have hin' : a.memberID ∈ γr.raft.raft.cfg := by rw [← Hrd]; exact hin
          exact Hmem.1 _ hin'
        ihave ⟨Hrv, Hrdb⟩ := revokeOwn_take3 E rq hpl $$ [Hrdat]
        · iframe Hrdat HGI
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (srvClaimM γr A₀) false (by intro h; cases h) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) no claim evidence without `v3`
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (srvClaimM γr A₀) (srvIds E (appliedTableM γr A₀).ids) false $$ []
        · rw [apply.grantEv_v2]; itrivial
        ihave Hle : apply.lpEv E rq (srvClaimM γr A₀) (srvIds E (appliedTableM γr A₀).ids) false
            iprop(True) $$ []
        · rw [apply.lpEv_v2]; itrivial
        wp_apply Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA fv.lg e m ua fv.w false E wn iprop(True) iprop(True) iprop(True) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) none x.log
          _ _ U (srvClaimM γr A₀) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ $$ [HKV Htk Htt HRD HFSE HSpF HRS HLt HEv Hrv Hclh Hlro Hlw Hle Hge]
          as %ar %id ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, -, %Hid, %x', %out, HKV, -, HLt, HEv, Hrv, HRS, %Hgo,
            -, -, %Hstep0, -, -, -⟩
        · iframe Happl Hwok' HRD He HKV Htk Htt Hcp HFSE HSpF HRS HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · simp only [waitRegdOpt]; itrivial
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · iexact Hlgnn
          iframe Hcx
          iframe Hcpq
          ipureintro
          exact ⟨⟨hdecL, hid, hrq', HaOn ▸ hdk, fun h => absurd h (by decide), apply.dispatchModeOk_false,
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_noV3 _ _⟩, ⟨fun _ h => absurd h (by decide), Hwn⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn $$ HKV
        replace Hstep0 := And.intro (apply.applyStep_of_Cl apply.not_claimSkips_false Hstep0.1) Hstep0.2.2
        have Hstep := Hstep0.1
        ihave Hrdat := Hrdb $$ Hrv
        ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
        ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
        ihave Hbo := Hbo $$ HplB Hrt HlhB0 HubB0 Hq
        iunfold apply.applyTok at Htt
        irename Htt => Hmr
        rw [(idsA_false rq out _).1, (idsA_false rq out U).2]
        icases HRS with ⟨%t, -, HRS⟩
        rw [restOutA_false E.lm rq x x' out _ t _ hpl Hstep,
          apply.restLeasesWith_comm (apply.restAfter rq false) (apply.restAfter_restGrantT rq false),
          ← restEntryV2_req m rq r Htyp hdata hdec]
        rw [apply.claimNext_false]
        ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS HLt HEv Hclh Htag]
        · iunfold srvRestRpM
          iframe Hclh Htag
          iapply (srvRestRpMB_eq_at E γr A₀ _).2
          isplitl [HRS HLt]
          · iapply (srvRestAt_open E _ _).2
            iexists f
            iframe HRS HLt HGI HRq
            ipureintro; exact Hfb
          iunfold srvEver; iexists U; iframe HEv; ipureintro; exact HUok
        tailR
      · -- an admin request: the auth row's admin steps (`adminEntryOn`), nothing applied
        icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
          #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        ihave #HUA := srvUberOn_adm_win s E wn γa ua stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
        · iframe Huon Hb Hasf Hwbc
          iexact Hsteps
        ihave Htk := apply.bkToks_false (BLf' := apply.noRd) _ _ _ _ _ _ _ _ _ _ $$ Htk
        iapply wp_fupd
        (try wp_auto)
        wp_apply adminEntryOn_win hAd E.adminGate fv.lg e m ua fv.w false E wn iprop(True) iprop(True) iprop(True) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) none γa stl
          bel T Pk Wb sa _ hs (srvIds E (appliedTableM γr A₀).ids) apply.noRd _ hM hns HPk $$ [HKV Htk Htt HRD Hfu Htie HT Htp HRS Hlc Hawt]
          as %ar %id ⟨HRD, Htt, Hrt, #Har, -, %Hid, %x', %out, HKV, %Hstep0, -, -, -, HRS, HT,
            Htp, %hs', %sa', Hfu, Htie, %Hsa', -, -, -⟩
        · simp only [↓reduceIte, Bool.false_eq_true]
          iframe HUA Hwok' HRD He HKV Htk Htt HT Htp Hlend HRS Hlc Hawt
          isplitr
          · simp only [waitRegdOpt]; itrivial
          isplitr
          · iexact Hlgnn
          isplitr
          · ipureintro; exact ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, adminGate_of_noAdmin Hgate (fun hau => Hna0 hau m HmA Htyp hdata rq hdec) hadm, fun _ => by first | rfl | trivial⟩
          isplitr
          · ipureintro; exact Hch
          iframe Hfu Htie; ipureintro; exact Hhl
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn $$ HKV
        obtain ⟨Hstep, -, -⟩ := Hstep0
        ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
        ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
        ihave Hbo := Hbo $$ HplB Hrt HlhB0 HubB0 Hq
        iunfold apply.applyTok at Htt
        irename Htt => Hmr
        have hsa' : sa' = sa := by simpa using Hsa'.2
        ihave HAR := Hcl $$ %hs' %sa Hfu Htie %(by rw [← hsa']; exact Hsa'.1) HT Htp
        obtain ⟨h1, h2⟩ := adminKindOk_noCluster rq hadm
        have hR : restEntryV2 m r = r := by
          rw [restEntryV2_req m rq r Htyp hdata hdec, apply.restAfter_other rq _ _ h1 h2 (adminKindOk_nonAlarm rq hadm)]
        ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS HLt HEv Hclh Htag]
        · rw [hR]
          iunfold srvRestRpM
          iframe Hclh Htag
          iapply (srvRestRpMB_eq_at E γr A₀ _).2
          isplitl [HRS HLt]
          · iapply (srvRestAt_open E _ _).2
            iexists f
            iframe HRS HLt HGI HRq
            ipureintro; exact Hfb
          iunfold srvEver; iexists U; iframe HEv; ipureintro; exact HUok
        ihave HFS : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        tailR
      · -- an auth query at a replay: checked at most
        query_replay (srvApi.srvChan γ ρ.lw)
  simp only [↓reduceIte]
  wp_start as ⟨Hrtm, #Hsup, #Hsrv, #Hewo, #Hreg, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, Hao, #HLv,
    #Hcm, Hka, HRS, %Hmc, #HAm, %HkA', %Hvi, %Hpo, Hv3, Htok⟩
  have HkA : uint.Z v = uint.Z γr.raft.ai0 + A.length ∧
      true = decide (uint.Z γr.kv.c0 < uint.Z m.index) :=
    ⟨HkA'.1, (decide_eq_true HkA'.2).symm⟩
  obtain ⟨Hp, Hok, Htyp, Hrb⟩ := Hpo
  -- (the claim tie's ghost) the apply thread's claim half, beside the rest buckets' rows
  iunfold srvRestM at HRS
  icases HRS with ⟨HRS, Hclh, Htag⟩
  ihave Htag := srvTag_mono E γr A (A ++ [m]) (List.prefix_append _ _) $$ Htag
  ihave #HsrvL := Hsrv
  ihave Hclh : apply.claimHalf E (kvClaim γr.kv A) $$ [Hclh]
  · rw [← srvClaimM_true]; iexact Hclh
  have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
  wp_apply wp_with_defer as %defer defer
  -- (keepfix-d) the entry's pair, for the consistent index's `SetConsistentIndex`
  ihave #HcpM := isServerM_ciPair _ _ _ _ _ _ _ A m (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv HAm
  -- (keepfix (c) step 1) the triple at the mirror, for the hook and the deferred store
  ihave #HcpT : □ Tripc γr.raft.raft.cl m.index m.term rt $$ []
  · imodintro; iunfold ciTripAt at Hsup; iapply Hsup; iexact HcpM
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%Hrd, #Hsci, #Hlp, ⟨%fv, #Hfv⟩, #Hat, #Hgen, -, -, -, #Hsite⟩
  ihave #Hat' := Hat
  iunfold srvAtomicsM at Hat'
  icases Hat' with ⟨#Hainv, -, #Hkvi⟩
  ihave #Hmono := appliedMono_of_invM s E γr $$ Hainv
  ihave #Huon := srvKVInvsM_uberOn _ _ _ $$ Hkvi
  ihave #Hkvi : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkIg, -, #HrIg, #Htie0, #HsI, %Hktie, %HNx, -, #HwTie, %Hgate⟩
  -- (D11 (β′), ledger amendment 2) no admin entry with auth off (lemma (i)), for the admin gate
  imod kv_log_noAdmin_off γr.raft γr.kv (A ++ [m]) $$ HkIg HrIg HAm with %Hoff0
  have Hna0 := fun hau m hm ht hd rq hdec => authOffKind_admin (Hoff0 hau m hm ht hd rq hdec)
  -- (2026-12-12, ledger ae1048086e) a normal entry comes after the boot log (`srvMemCover`'s guard)
  ihave %HGb := srvBootPast_normal_inv γr.raft k0 A m Htyp $$ [HrIg HAm]
  · iframe HrIg HAm
  have HwOk := Hktie.1
  have ⟨hNxP, hNxT, hCpP, hCpT⟩ := HwOk
  imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait x sa (srvBeOwnLent s E ρ.lw) $$ Hkvi HKV with
    ⟨HKV, #Hcx, -, -, %Hwf⟩
  obtain ⟨_, -, Hlx⟩ := Hwf
  icases srvApplyKVOn_authOn s E ρ.wait x sa (srvBeOwnLent s E ρ.lw) $$ HKV with ⟨HKV, %HaOn⟩
  -- the mode-`on` model before the entry: `(sa, x.log, kvLeases γr.kv A)`, the start's chain
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hka, %Hxch0⟩
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %Hxl⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) $$ [Hka]
  · iunfold kvAppliedOn; iframe Hka; ipureintro; exact Hxch0
  -- the model's step (E2 of the auth plan): the entry admitted and determinate, its state after
  -- (lease timing S5 stage B, ledger 2026-12-07) the fold masks a claimed revocation a later claim superseded
  by_cases hrs : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m
  · let links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw
    let prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True)
    let loan := false
    have nops := NormalMaskedOps.plain (GF := GF) qo
    have haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
        ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝ := by
      intros; iintro -; ipureintro; intro h; exact (Bool.false_ne_true h).elim
    masked_on (srvApi.srvChan γ ρ.lw) (srvUberOn_kv_win (γA := γ) (lw := ρ.lw))
  imod kv_applied_step_on_ns E γr A m x sa _ (kvEntryOn_len _ _ sa x _ m Hok Hlx) hrs
    $$ Hkvi Hka HAm with ⟨%Hpe, Hka⟩
  obtain ⟨Hpe, Hdet, Hxch, Hch0, Hxcr⟩ := Hpe
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkI', -, #HrI', -, -, -, -, %Hrows', -⟩
  -- (auth-lease S3a rev 7) the entry at the environment's lease mode (`srvKVInvs`'s `lm = E.lm`)
  have hlmE : γr.kv.lm = E.lm := Hrows'.1
  have hpreE : γr.raft.pre = [] := Hrows'.2.1
  have Hpe : plainEntryOn E.lm m := by have h := Hpe; rw [hlmE] at h; exact h
  cap_facts
  imod (kvInvOn_keysA γr (A ++ [m])) $$ HkI' HrI' HAm with %HkeysA
  icases kvAppliedLOn_nx _ _ _ _ HkeysA $$ Hka with ⟨Hka, #Hkc⟩
  -- (d6 round (B) B2, layer C) the entry's KV model step, read off the model's state after it: the identity when the
  -- state's log is the one before (the closes' and the skip's identity rows)
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %HkE⟩
  have hKm : kvModel γr.kv (A ++ [m]) = (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 := by
    unfold kvModel; rw [← HkE]
  have hidE : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log →
      kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := fun h => by
    unfold kvModel; rw [← HkE, ← Hxl]; exact h
  have hiA : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1 := by omega
  -- (#90 r47, ledger 2026-12-09 r47) the claim before the entry does not wrap when a lease-primary entry moves it: it
  -- counts the applied log's `LeasePrimary` entries, at most `|A|`, and `m.index = ai0 + |A| + 1` is a `w64`
  have hnwA : uint.Z (kvClaim γr.kv A) + 1 < 2 ^ 64 := by
    have hb : uint.Z m.index < 2 ^ 64 := by word
    have h0 : 0 ≤ uint.Z γr.raft.ai0 := by word
    have hl := kvClaim_le_length γr.kv A (by omega)
    omega
  iunfold srvFieldsAtM at Hfv
  icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
    #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
  ihave %hplain : ⌜E.PrB = (fun _ _ => iprop(True))⌝ $$ []
  · icases Halm with ⟨-, #Hbh, -⟩
    iapply srvBeHooked_prB $$ Hbh
  have hlegacy : γr.kv.au = true → E.adminGate := by
    have h := srvEnvOk_legacy HEo hplain
    simp only [ReqNames.kv, Hrd] at h
    exact h
  have Hgate : E.adminGate = (γr.kv.au = true) := propext ⟨Hgate, fun ha => hlegacy ha⟩
  ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
  ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
  ihave #Pnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Palm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Phum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
  · iPkgInit
  ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Perrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
  · -- the entry `i = p + 1`, above `ci`
    icases Hv3 with ⟨Happ, %Hv3, %Hcep⟩
    obtain ⟨hi, hlt, hce, hld⟩ := Hv3
    have hi0 : m.index ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
    have hv : uint.Z γr.kv.c0 < uint.Z m.index := of_decide_eq_true HkA.2.symm
    -- (C1's A2) the rights at the entry: kept, or (an `Authenticate`) its token's right minted
    ihave HtokA := srvTokRights_next γr.raft E _ m.index hce $$ Htok
    wp_auto
    wp_if_destruct
    · -- no data: processed with no writes
      icases HtokA with ⟨Htok, -⟩
      have hnil : m.data = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
      ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) (sa, x.log, kvLeases γr.kv A) $$ [Hka]
      · irevert Hka; rw [kvEntryOn_nodata γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m hnil]; iintro Hka
        iexact Hka
      ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x sa _ m.index hiA (Hxch.trans (kvChainAt_snoc_noAlarm γr.kv A m (fun _ hd => absurd hnil hd)).symm)
        (by rw [crevOf_snoc_nodata γr.kv A m hnil]; exact Hxcr) $$ Hka
      ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
      · ihave HRS := srvRestM_nodata E γr A m Htyp hnil $$ HRS
        iunfold srvRestM
        rw [srvClaimM_snoc_noop γr A m (Or.inl hnil), srvClaimM_true]
        iframe HRS Hclh Htag
      icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
      · iframe HRS HAm
      imod applied_predepositM s E γr v m.index x.log x.log Hvi (List.prefix_refl _) (srvClaimM γr (A ++ [m]))
        $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
      ihave HRS := HRSw $$ Hcq
      ihave HKV : iprop(∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
          $$ [HKV Hpre Hka HRS]
      · iexists x, apply.ApplyOut.skipped, sa
        iframe HKV Hpre Hka HRS
        isplitr
        · ipureintro; unfold entryStep; rw [ite_eq_left hnil]; exact ⟨rfl, rfl⟩
        iunfold entryDelivered; ileft; ipureintro; left; exact hnil
      wp_apply hN fv.firstCommit
      · iexact Hnot
      iunfold isServerCI at Hsci
      icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
      imod skip_done_srvOpt qo γ st m.index γr ρ.lw E A m Hp hi hlt hiA.symm (kvModel_snoc_nonwrite γr.kv A m (Or.inl hnil))
        (by rw [kvClaim_snoc, (claimStep_of_noop (Or.inl hnil)).1])
        $$ Hinv Hlp HAm Hst with Hst
      (try wp_auto)
      tail_skip
    · -- data: the applier, in one critical section after the hook, or without writes
      iunfold isServerCI at Hsci
      icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
      have hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
          uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st := ⟨Hp, hi, hlt, hce, hld⟩
      have hdata : m.data ≠ [] := by
        intro h; apply Hif
        have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
        have h2 := Hdlen.2
        have h1' : (sint.Z d.len).toNat = 0 := h1.symm
        have h3 : sint.Z d.len = 0 := by omega
        word
      obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
      have hdec := hdecL.1
      iunfold srvApplyKVOn at HKV
      icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩, Hrdat⟩
      icombine Hw Hw' gives %Hweq
      subst Hweq
      -- (auth-lease S4 item 7b) the entry's window, its target the items of the model log after the entry
      imod (srvApplyKVW_push hPers hReach E _ HEo.2.2.1.2.1 HwOk ua x _
          (kvEntryOn_extends γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m)) $$ [HKV]
        with ⟨%wn, %Hwn, HKV⟩
      · iframe HsI HwTie HKV
        iintro %_ !>
        rw [HNx]; iexact Hkc
      have Hwn2 : E.lg = true → ∀ s0 T0, wn = some (s0, T0) → T0 = srvApi.itemsOfLog
          (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 :=
        fun hlg s0 T0 h => by obtain ⟨s1, hs1⟩ := Hwn.2 hlg; rw [hs1] at h; cases h; rfl
      obtain ⟨HEP, HEf, HEnn⟩ := HE
      -- the floor its proposer recorded with the entry's claim (and the committed log it is in)
      have he : entryWaitOk ρ E m = iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) := by
        unfold entryWaitOk; rw [ite_eq_left Htyp]
      ihave #Hewo' : iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) $$ []
      · rw [← he]; iexact Hewo
      icases Hewo' with ⟨#Hewc, %Lw, #HLw, %HmLw'⟩
      have HmLw := HmLw'.1
      ihave ⟨%γf, %kid0, #Hcl0, -⟩ := Hewc $$ %rq %id0 %(⟨hdata, hdec, hid⟩)
      ihave #Hgen' := Hgen
      iunfold srvGenAt at Hgen'
      icases Hgen' with ⟨%gidg, -, #Hidg⟩
      -- (R2c) by the claim's key: the incarnation's own claim, or another key's (another
      -- member's, or an earlier incarnation's): no waiter here, the empty floor
      ihave Hfl : iprop(|={⊤}=> ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
          (⌜kid0 = ρ.ids.key⌝ -∗ floorAt γf F)) $$ []
      · by_cases hpx : kid0 = ρ.ids.key
        · ihave #Hcl0o : idClaim ρ.ids id0 m.data γf $$ []
          · iunfold idClaim; rw [← hpx]; iexact Hcl0
          imod idClaim_fact ρ.ids gidg (srvFloorFact E) id0 m.data γf ⊤ (by simp)
            $$ Hidg Hcl0o with Hff
          icases Hff with >#Hff
          iunfold srvFloorFact at Hff
          iunfold srvFloorFacts at Hff
          icases Hff with ⟨%F, #HfF, #HcF⟩
          imodintro
          iexists F
          iunfold srvApi.kvLogLb
          iframe HcF
          iintro -
          iexact HfF
        · ihave HcF : iprop(|==> srvApi.kvLogLb E.γs ([] : mvcc.Log)) $$ []
          · iunfold srvApi.kvLogLb; iapply monoListLbOwn_nil
          imod HcF with #HcF
          imodintro
          iexists []
          iframe HcF
          iintro %hpx'
          exact absurd hpx' hpx
      imod Hfl with ⟨%F, #HcF, #HfFo⟩
      ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Papp
      icases Hai with ⟨-, -, #Hev⟩
      ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq, HEv⟩ := srvRestMB_open E γr A $$ HRS
      rcases Hpe Htyp hdata rq hdec with ((hpL | hgr | hgr | hpr | hget) | ⟨hadm, hns⟩) | hcp | hqr
      rotate_left
      · -- (auth-lease S3a §6) a grant: `apply.Apply` (the auth layer passes a grant through), the
        -- log kept, the table the model's step (`kvEntryOn_grant`)
        have hg := hgr.2
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hgr.2.1]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hg.2.1
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hg.1]; rfl
        have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inl hgr)
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonGrant rq h hg.1,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hg.1 (by decide))⟩)
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m =
            (sa, x.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) :=
          kvEntryOn_grant _ _ _ m rq hdec hg
        hook_pre (fun _ : apply.Outcome => True) (fun _ => hidE (by rw [hkeepM])) apply.bkRd (.inl rfl) (by rw [hg.1]; decide)
        ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
        · simp only [apply.certPreV, ↓reduceIte]
          iapply kv_certPre_grantOn E γr.raft γr.kv HNx x.chain rq x.log hg.1
          have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
          iapply nxPair_withEq E _ _ hl0 $$ HnxE
          irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
          hdata hdec
        ihave Hrv : apply.revokeOwn E rq $$ []
        · rw [apply.revokeOwn_nonRevoke E rq (by rw [hg.1]; decide)]; itrivial
        imod kv_entry_grantFresh_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hgf
        ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPre E γr.kv A m rq Htyp hdata hdec hpG hlmE Hgf
          $$ [$HGI $HEv]
        ihave #Hgpq := srvGrantIf_permPG E rq hpG $$ HGI
        ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (by rw [hg.1]; decide)
        ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
        ihave #HGf := apply.v3Gate true _ $$ HGf
        ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`): none but for a lease-primary claim
        ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
        · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by rw [hg.1]; decide)]; itrivial
        -- (#90 S8c, 5e texts 3 and 4′, ledger pg70; pg74) the grant's evidence (`grantEv`, the server's `srvGrantEv`
        -- and `srvGrantTtlEv`, `kv_grantEvs_on`): in a revocable deployment the table after the entry holds the grant at
        -- `grantIdsOk` (the server's chain lets a grant through, `chainTable_grant`)
        have hTt0 : appliedTableM γr (A ++ [m]) =
            dispatchTable x.chain rq true (appliedTableM γr A) := by
          rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hg.1]; decide)) HxchP Hch0,
            kvEntryOn_grant _ _ _ m rq hdec hg]
          simp only
          rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
        have hfixG : E.GrantEv = srvGrantEv γr.kv ∧ E.GrantTtlEv = srvGrantTtlEv γr.kv := by
          have HEo2 := HEo
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo2
          exact ⟨by rw [hfix.gev, ← Hrd], by rw [hfix.gtev, ← Hrd]⟩
        have hlgG : E.lg = true := apply.AEnv.lg_true_of_lm hgr.1
        imod applyKV_lendTag E γr A (A ++ [m]) wn hlgG $$ [$HKV $HLt $Htag $HAm]
          with ⟨HKV,HLt,Htransfer,HtakeTag⟩
        imod kv_grantEvs_on γr.raft γr.kv A m rq hdec hg.1 Htyp hdata $$ HkI' HrI' HAm with Hgev
        ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ [Hgev Htransfer]
        · unfold apply.grantEv
          rw [ite_eq_left ⟨hg.1, rfl⟩]
          isplitr
          · ihave #HbhG : srvBeHooked s γ ci γr.raft.raft.cl E (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
            · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
            iunfold srvBeHooked at HbhG
            icases HbhG with ⟨%Bg, %bhg, %lgg, %gxg, %Hbp, -, -, -, #HlockG, -⟩
            iunfold apply.grantBackendAt
            isplitr
            · ipureintro; exact hplain
            rw [Hbp.1]
            iintro !> %B Htie
            iunfold srvBkTie at Htie
            icases Htie with %hB
            subst B
            isplitr
            · iunfold srvBkTie; ipureintro; rfl
            iunfold apply.grantBackend
            iexists mvcc.api.mvccW gxg
            rw [Hbp.2.2.2.1]
            iapply (srvHookLock_backend _ _ _ _ _ _ _ _); iexact HlockG
          isplitr [Htransfer]
          rotate_left
          · iintro %g %hgq
            rw [srvIds_lg E _ hlgG]
            iunfold apply.grantTransfer
            iapply domainTransfer_for E _ _ _ _ ?_ ?_ $$ Htransfer
            · intro hok
              rw [hTt0]
              unfold dispatchTable
              rw [if_neg (by rw [hg.1]; decide), chainTable_grant x.chain rq g _ hg.1 hgq,
                if_pos ⟨hok.1, (leaseGrantOk_iff _ _ _).2 hok.2⟩]
              simp [LeaseTable.ids]
            · intro _ heq
              have := congrArg List.length heq
              simp at this
          iunfold apply.grantPayload
          iintro %g %hgq %hok
          rw [hfixG.1, hfixG.2]
          iapply Hgev $$ %g %hgq
          ipureintro
          intro hrev
          have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hlmE, hrev]; decide)
          rw [srvIds_lg E _ hlg, appliedTableM_true, hpreE, List.nil_append] at hok
          have e1 := hTt0
          rw [appliedTableM_true, appliedTableM_true, hpreE, List.nil_append, List.nil_append] at e1
          rw [e1]
          unfold dispatchTable
          rw [if_neg (by rw [hg.1]; decide), chainTable_grant x.chain rq g _ hg.1 hgq,
            if_pos ⟨hok.1, (leaseGrantOk_iff _ _ _).2 hok.2⟩]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        wp_apply Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ _ U (kvClaim γr.kv A) (ccOk_false_nc (by rw [hg.1]; decide) (by rw [hg.1]; decide) (by rw [hg.1]; decide) (by rw [hg.1]; decide)) $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
              ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr,
                %Hstep0, HRes, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
          iframe Hcpq
          ipureintro
          exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
            fun _ => apply.cmpAdmit_nonCmp _ _ (by rw [hg.1]; decide),
            apply.dispatchModeOk_nonKV (by rw [hg.1]; rfl) (by rw [hg.1]; decide),
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
            ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
              rw [backendStep_keep rq x.log oc (by rw [hg.1]; rfl) (by rw [hg.1]; decide) hb, hkeepM]), Hwn.1⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hg.1]; decide))
        replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
        have hkeep := applyStep_grant rq hg true x x' out Hstep0.1
        have hc' := hkeep.1
        have hmod : (sa, x'.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) =
            kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hkeepM, hkeep.2]
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (by rw [hg.1]; rfl)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hg.1]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hg.1 (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by rw [hg.1]; decide) $$ [$HLt $HRS]
        ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (plainOrCmpG_lg E rq hpG) HUok
          $$ HEv
        ihave ⟨HGr, HRes, #Hgrq⟩ := grantReqA_of_res E rq true x.log ar out $$ [$HGr $HRes]
        have hTt : appliedTableM γr (A ++ [m]) =
            dispatchTable x.chain rq true (appliedTableM γr A) := by
          rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hg.1]; decide)) HxchP Hch0,
            kvEntryOn_grant _ _ _ m rq hdec hg]
          simp only
          rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
        · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
              srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
          iapply srvRestT_applyG E γr A m rq true x x' out f _ _ Htyp hdata hdec HkA.2 hTt
            (by rw [hg.1]; decide) (fun _ => hgr) (fun r => restOut_grant rq true x x' out r hg Hstep0.1)
            Hstep0.1 Hfb
          iframe HGI HRq Hgrq HLt HRS HEv
          ipureintro; exact Hgo
        imod srvApplyKVW_takeTag E γr (A ++ [m]) hlgG $$ [$HKV $HRS $HtakeTag] with ⟨HKV,HRS,Htag⟩
        ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
        · iPkgInit
        ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Plea
        ihave HAu : authnArM true E ar rq out $$ []
        · iapply (authnArM_of_ne true E ar rq out (by rw [hg.1]; decide))
        ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        tail_on sa (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) (hidE (by rw [hkeepM]))
      · -- (auth-lease S3a §6) a revocation: the latest-state triple (`kvSpecL`: the auth layer checks a
        -- revocation, `authKVKind`), the verdict at the row's history; refused, the model's table kept,
        -- applied, the lease dropped (`revokeOn_after`)
        have hr := hgr.2
        have hk := hr.1
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hk]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hr.2.1
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hk]; rfl
        have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inr (Or.inl hgr))
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonRevoke rq h hk,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hk (by decide))⟩)
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        ihave ⟨Hrv, Hrdb⟩ := revokeOwn_take E rq (Or.inl hpG) $$ [$Hrdat $HGI]
        icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc,
          #Hasf, #Hlend, #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        ihave ⟨%stl', #Hasf', #HUK⟩ := srvUberOn_kv_win s E wn γa ua hM T $$ []
        · iframe Huon Hb
        icombine Hasf Hasf' gives %Hst
        have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
        subst Hst'
        ihave ⟨HL, HLback⟩ := auth.ownFuT_lend stl γa hs $$ [Hfu Htie]
        · iframe Hfu Htie
        ihave HL : auth.latestResC stl (.on γa) T hs $$ [HL HT]
        · iunfold auth.latestResC; iframe HL; simp only [auth.authWHeldM]; iexact HT
        -- the model's state at the entry: its keys' leases live, no id `0`
        imod (kvInvOn_log0 γr.raft γr.kv) $$ HkI' with %Hln0
        have hSm : (sa, x.log, kvLeases γr.kv A) =
            kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) (kvMask γr.kv.c0 A) := Hxl
        have hSm' : (sa, x.log, kvLeases γr.kv A) = kvFold γr.kv A := Hxl
        have hlive : liveSt (kvLeases γr.kv A).ids (mvcc.stateAfter x.log) := by
          have h := liveSt_kvRaftOfOn γr.kv.c0 γr.kv.ch0 (kvMask γr.kv.c0 A) (srvAuthSt0, γr.kv.log0, [])
            (fun kv hkv => Or.inl (mvcc.stateAfter_leaseZero γr.kv.log0 Hln0 kv hkv))
          rw [← hSm] at h; exact h
        have h0 : W64 0 ∉ (kvLeases γr.kv A).ids := by
          have h := kvRaftOfOn_ne0 γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) (kvMask γr.kv.c0 A)
            (by simp [LeaseTable.ids])
          rw [← hSm] at h; exact h
        have hcfr : apply.capFree (nsAt γr.kv A) rq := fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hk))
        have hXl : ∀ oc, apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids)) oc →
            oc.logAfter x.log = (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 := by
          intro oc hX
          rw [apply.capOut_of_free _ hcfr] at hX
          have h1 := hX.1; rw [hM] at h1
          exact revoke_log_cap γr.kv A x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hr γa hs Hhl hlive h0 Hdet HxchC oc h1
        have hidX : apply.closeOk x.chain rq x.log E.lg (srvIds E (appliedTableM γr A).ids)
            (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) x.log →
            kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
          rintro ⟨oc, -, hX, -, hl⟩
          exact hidE ((hXl oc hX).symm.trans hl)
        hook_pre (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) hidX apply.bkRd (.inl rfl) (by rw [hk]; decide)
        ihave #HcpW : apply.certPreVW true E x.chain rq x.log
            (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) $$ []
        · iapply certPreVW_of_log E γr.raft γr.kv HNx x.chain rq x.log _ _ hXl
          isplitl []
          · iexact Hkc
          · iexact HnxE
        ihave #HcpW := apply.certPreVW_guard (kvClaim γr.kv A) true E x.chain rq x.log _ $$ HcpW
        have hlgR : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [hgr.1]; decide)
        imod applyKV_lendTag E γr A (A ++ [m]) wn hlgR $$ [$HKV $HLt $Htag $HAm]
          with ⟨HKV,HLt,Htransfer,HtakeTag⟩
        ihave HKV := applyKV_kvOwnPre true E wn ua x (srvIds E (appliedTableM γr A).ids)
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [HKV Hhk Hst Happ Hrtm Hbe HlhB HubB Htransfer]
        · iframe HKV Hhk Hst Happ Hrtm Hbe HlhB HubB HcpT
          isplitr; · ipureintro; exact hpre
          iunfold apply.revokeTransfer
          iintro %_hgate %lid %hlid %hpass
          obtain ⟨oc,hX,hne⟩ := hpass
          rw [apply.capOut_of_free _ hcfr] at hX
          have hX' := hX.1
          rw [hM] at hX'
          obtain ⟨hno,-⟩ | ⟨-,hyes⟩ := kvGrantedL_of_kvOutL γa hs sa Hhl (.quota .backend) rq x.log oc hX'
          · exact absurd hno hne
          rw [srvIds_lg E _ hlgR]
          iapply domainTransfer_for E _ _ _ _ ?_ ?_ $$ Htransfer
          · intro hmem
            have hnew : appliedTableM γr (A ++ [m]) = (appliedTableM γr A).filter (·.1 != lid) := by
              exact congrArg Prod.fst (ilModel_revoke γr k0 A m rq lid Htyp hdata hdec hr hlid hv
                Hch0 (by rw [hpreE,List.nil_append]; exact hrs)
                (by rw [hpreE,List.nil_append,← hSm']; exact hyes) hmem)
            rw [hnew]
            simp only [LeaseTable.ids, List.filter_map]; rfl
          · intro hmem heq
            have hmem' := hmem
            rw [← heq] at hmem'
            simp at hmem'
        (try wp_auto)
        wp_apply Apply_kvSpecL_win hK fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ (.quota .backend) (auth.latestResC stl (.on γa) T) hs _
            (kvClaim γr.kv A) (nsAt γr.kv A) $$ [Hclh Hlro HKV Htt HRD HFSE HSpT HRS HLt Hrv HL] as %ar %id
              ⟨Hclh, Hlro, Htt, Hrt, HRD, HFS, Hrv, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HRS, HVr, %Hstep0,
                HRes, -, HL, %HXo, -, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe HUK Hwok' HRD He HKV Htt HcpW HFSE HSpT HRS HLt Hrv HL Hclh Hlro
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe HcF
          isplitr
          · ipureintro; exact ⟨hdecL, hid, hrq', HaOn ▸ hdk⟩
          ipureintro
          refine ⟨⟨fun hlg _ _ ⟨oc, hX, hne⟩ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc' hb _ => by
              have h1 : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log oc' := by
                have := kvOutL_of_pass _ hs _ _ rq x.log oc oc' hX hne (Or.inl hb); rwa [hM] at this
              exact revoke_log_cap γr.kv A x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hr γa hs Hhl hlive h0 Hdet HxchC oc' h1), Hwn.1⟩,
            by rw [HxchC, hAuthOn], by rw [hk]; rfl, fun _ _ _ => hplain⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        -- (lease timing S5 stage B, ledger 2026-12-07) the apply thread's claim `kvClaim` of the applied log
        by_cases hsk : apply.claimSkips (kvClaim γr.kv A) rq true
        · exact absurd ((claimSkips_iff_revokeSkipped Htyp hdata hdec (decide_eq_true hv).symm).mp hsk) hrs
        have HnSk := hsk
        replace Hstep0 := And.intro (apply.applyStep_of_Cl hsk Hstep0.1) Hstep0.2
        have hsk' : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m :=
          fun h => hsk ((claimSkips_iff_revokeSkipped Htyp hdata hdec (decide_eq_true hv).symm).mpr h)
        have HXo' : ∀ o b, out = .dispatched o b → apply.kvOutL (.on γa) hs
            (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log o := by
          intro o b h; have hx := HXo o b h rfl; rw [apply.capOut_of_free _ hcfr] at hx
          have := apply.kvOutL_of_Cl HnSk hx; rwa [hM] at this
        obtain ⟨hc', o, bo, lt'', hout, hmod, hob⟩ := revokeOn_after_cap γr.kv A sa
          (kvLeases γr.kv A) x x' m rq out Htyp hdata hdec hv hr γa hs Hhl
          hlive h0 Hdet HxchC Hstep0.1 HXo'
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_of_kvOutL γa hs sa Hhl rq x.log _ out HXo'
            (fun o _ _ => leaseExact_revoke rq hk _ x.log o)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hk]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hk (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        iunfold auth.latestResC at HL
        icases HL with ⟨HL, HT⟩
        simp only [auth.authWHeldM]
        ihave ⟨Hfu, Htie'⟩ := HLback $$ HL
        ihave HAR := Hcl $$ %hs %sa Hfu Htie' %Hhl HT Htp
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave HEv := srvEver_snoc E A m $$ HEv
        ihave Hrdat := Hrdb $$ Hrv
        -- the auth-on table before and after: the model's (an empty raft prefix, `srvKVInvs`)
        have hpre0 : γr.raft.pre = [] := hpreE
        have hTA : appliedTableM γr A = kvLeases γr.kv A := by
          rw [appliedTableM_true, hpre0, List.nil_append]
        have hTA' : appliedTableM γr (A ++ [m]) = lt'' := by
          rw [appliedTableM_snoc_chain γr A m x.chain (by rw [hpre0, List.nil_append]; exact hsk') HxchP Hch0, hpre0,
            List.nil_append, ← hSm', ← hmod]
        have hoT : ∃ o b, out = .dispatched o b ∧
            ((o = .rejected .auth ∧ appliedTableM γr (A ++ [m]) = appliedTableM γr A) ∨
              (∃ l ns, o = .applied l ns ∧
                appliedTableM γr (A ++ [m]) = backendTable rq (appliedTableM γr A))) := by
          refine ⟨o, bo, hout, ?_⟩
          rw [hTA', hTA]
          exact hob
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
        · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
              srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
          iapply srvRestT_applyR E γr A m rq out f _ _ Htyp hdata hdec HkA.2 hgr hoT Hfb
          iframe HGI HRq HLt HRS HEv
        imod srvApplyKVW_takeTag E γr (A ++ [m]) hlgR $$ [$HKV $HRS $HtakeTag] with ⟨HKV,HRS,Htag⟩
        ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
        · iPkgInit
        ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Plea
        ihave HAu : authnArM true E ar rq out $$ []
        · iapply (authnArM_of_ne true E ar rq out (by rw [hk]; decide))
        ihave HGA0 := grantArM_not_grantW E ar rq out (by rw [hk]; decide)
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        tail_on sa lt'' (hidE (by rw [← hmod]; exact Hne.1))
      · -- (lease timing S5 stage B, ledger 2026-12-07) a lease-primary claim: `apply.Apply` (no admin
        -- permission, no check of the auth layer), nothing written: the model's state kept (`kvEntryOn_primary`);
        -- as the grant's arm
        have hl := hpr
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hl.1]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hl.2.1
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hl.1]; rfl
        have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inr (Or.inr hpr))
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => by unfold apply.adminKindOk at h; rw [hl.1] at h; exact h,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hl.1 (by decide))⟩)
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m =
            (sa, x.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) :=
          kvEntryOn_primary _ _ _ m rq hdec hl
        hook_preLP (fun _ : apply.Outcome => True) apply.bkRd (fun _ => rfl)
        ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
        · simp only [apply.certPreV, ↓reduceIte]
          iapply kv_certPre_primaryOn E γr.raft γr.kv HNx x.chain rq x.log hl
          have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
          iapply nxPair_withEq E _ _ hl0 $$ HnxE
          irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
          hdata hdec
        ihave Hrv : apply.revokeOwn E rq $$ []
        · rw [apply.revokeOwn_nonRevoke E rq (by rw [hl.1]; decide)]; itrivial
        imod kv_entry_grantFresh_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hgf
        ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPre E γr.kv A m rq Htyp hdata hdec hpG hlmE Hgf
          $$ [$HGI $HEv]
        ihave #Hgpq := srvGrantIf_permPG E rq hpG $$ HGI
        ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (by rw [hl.1]; decide)
        ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
        ihave #HGf := apply.v3Gate true _ $$ HGf
        ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`), the server's (`srvLpFix.lpev`): L1
        -- `kv_claimPfx_on` gives the prefix `Pc` through the claim, `kvInv_grantIds_nodup` its `Nodup`, `kvInv_claimSpendRec`
        -- the spend, `γlt`'s halves the inclusion (the rest buckets' table, which the entry keeps;
        -- `notes/lease-promise-ghost-s5c.md` §2.4); `True` off the revocable mode
        imod kv_claimPfx_on γr.raft γr.kv A m rq hdec hl.1 Htyp hdata hnwA $$ HkI' HrI' HAm with ⟨%Pc, #HPc, %hPc⟩
        imod kvInv_grantIds_nodup γr.raft γr.kv Pc ⊤ (fun _ _ => CoPset.mem_full) $$ HkI' HPc with %hnd
        have hfixL : E.LPEv = srvLPEv γr.kv E.lg := by
          have HEo2 := HEo
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo2
          rw [hfix.lpev, ← Hrd]
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
        · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by rw [hl.1]; decide)]; itrivial
        ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
        · unfold apply.lpEv
          rw [if_pos ⟨hl.1, rfl⟩]
          iintro %member %hmem
          isplitr
          rotate_left
          · have hno := (HEo.2.2.1.2.2.2.1.1 hplain).1
            obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo
            rw [hfix.force, hno]
            iintro %B Htie; iframe Htie; iunfold srvLPForce; itrivial
          rw [hfixL]
          unfold srvLPEv
          by_cases hrev : γr.kv.lm = .revocable
          · rw [if_pos hrev]
            have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hlmE, hrev]; decide)
            obtain ⟨hlast, hcl, htab, heqv⟩ := hPc
            obtain ⟨j, hj⟩ := hcl member hmem
            ihave #Hsp := kvInv_claimSpendRec γr.raft γr.kv (A ++ [m]) Pc _ member j hrev hj hlast.1 heqv $$ HkI' HPc HAm
            iframe Hsp
            isplitr
            · ipureintro; exact hlg
            iexists Pc
            iframe HPc
            ipureintro
            refine ⟨hlast, hnd, ?_⟩
            intro id hid
            rw [srvIds_lg E _ hlg, appliedTableM_true, hpreE, List.nil_append] at hid
            rw [htab, kvLeases_snoc_nonwrite γr.kv A m (Or.inr (Or.inr fun rq' h => by
              rw [hdec] at h; cases h; exact primaryPropOk_nonwrite rq hl))]
            exact hid
          · rw [if_neg hrev]
            itrivial
        wp_apply Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ _ U (kvClaim γr.kv A) (ccOk_false_nc (by rw [hl.1]; decide) (by rw [hl.1]; decide) (by rw [hl.1]; decide) (by rw [hl.1]; decide)) $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
              ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr,
                %Hstep0, HRes, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
          iframe Hcpq
          ipureintro
          exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
            fun _ => apply.cmpAdmit_nonCmp _ _ (by rw [hl.1]; decide),
            apply.dispatchModeOk_nonKV (by rw [hl.1]; rfl) (by rw [hl.1]; decide),
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
            ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
              rw [backendStep_keep rq x.log oc (by rw [hl.1]; rfl) (by rw [hl.1]; decide) hb, hkeepM]), Hwn.1⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hl.1]; decide))
        replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
        have hkeep := applyStep_primary rq hl true x x' out Hstep0.1
        have hc' := hkeep.1
        have hmod : (sa, x'.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) =
            kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hkeepM, hkeep.2]
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (by rw [hl.1]; rfl)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hl.1]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hl.1 (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by rw [hl.1]; decide) $$ [$HLt $HRS]
        ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (plainOrCmpG_lg E rq hpG) HUok
          $$ HEv
        ihave ⟨HGr, HRes, #Hgrq⟩ := grantReqA_of_res E rq true x.log ar out $$ [$HGr $HRes]
        have hTt : appliedTableM γr (A ++ [m]) =
            dispatchTable x.chain rq true (appliedTableM γr A) := by
          rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hl.1]; decide)) HxchP Hch0,
            kvEntryOn_primary _ _ _ m rq hdec hl]
          simp only
          rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
        · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
              srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
          iapply srvRestT_applyG E γr A m rq true x x' out f _ _ Htyp hdata hdec HkA.2 hTt
            (by rw [hl.1]; decide) (fun h => by rw [hl.1] at h; cases h) (fun r => restOut_primary rq true x x' out r hl Hstep0.1)
            Hstep0.1 Hfb
          iframe HGI HRq Hgrq HLt HRS HEv
          ipureintro; exact Hgo
        ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
        · iPkgInit
        ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Plea
        ihave HAu := authnArM_of_ne (GF := GF) true E ar rq out (by rw [hl.1]; decide)
        ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        tail_on sa (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) (hidE (by rw [hkeepM]))
      · apply_alarm (Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA)
          (⟨fun h => absurd h (by decide), fun _ _ _ => ⟨hplain, fun hn => absurd hn (by rw [hl.1]; decide)⟩⟩)
          (hook_pre (fun _ : apply.Outcome => True) (fun _ => hidE (by rw [hkeepM])) apply.bkRd (.inl rfl) (by rw [hl.1]; decide))
          (tail_on sa (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) (hidE (by rw [hkeepM])))
      rotate_left
      · -- (N3 3a-ii) a compaction in the cluster's compaction mode (`plainEntryOn`'s last disjunct):
        -- `apply.Apply` (the auth layer checks no permission of a compaction), the log and the model's
        -- state kept (`kvEntryOn_cmp`); its admission (`cmpAdmit`) and permit (`cmpPermRq`) from the
        -- entry's claim (`kv_entry_claim_on`), the permit over the cluster's reached revision
        have hk := hcp.1.1
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hk]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hcp.2.2
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hk]; rfl
        have hpC : plainOrCmp rq := Or.inr hcp
        have hnl := plainOrCmp_nonLease rq hpC
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonCmp rq h hk,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hk (by decide))⟩)
        imod kv_entry_claim_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hcl
        have Hxl' : x.log = kvModel γr.kv A := by unfold kvModel; rw [← Hxl]
        ihave #HA0 := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HAm
        imod (kv_revLbZ_of_rlogLb_on γr.raft γr.kv A ((kvModel γr.kv A).length - 1) (by omega))
          $$ HkI' HrI' HA0 with #HlbA
        ihave #Hgpq := srvGrantIf_perm E rq (fun h => absurd h hnl.1) $$ HGI
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m = (sa, x.log, kvLeases γr.kv A) :=
          kvEntryOn_cmp _ _ _ m rq hdec hcp
        hook_pre (fun _ : apply.Outcome => True) (fun _ => hidE (by rw [hkeepM])) apply.bkRd (.inl rfl) (by rw [hk]; decide)
        ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
        · simp only [apply.certPreV, ↓reduceIte]
          iapply kv_certPre_cmpOn E γr.raft γr.kv HNx x.chain rq x.log hcp
          have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
          iapply nxPair_withEq E _ _ hl0 $$ HnxE
          irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
          hdata hdec
        ihave Hrv : apply.revokeOwn E rq $$ []
        · rw [apply.revokeOwn_nonRevoke E rq hnl.2]; itrivial
        ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPreN E A rq hnl.1 $$ HEv
        ihave #Hcpq := cmpPermRq_of_entry E γr Hktie.2 A m rq Hcl Htyp hdata hdec hv $$ [$HlbA $HAm]
        ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
        ihave #HGf := apply.v3Gate true _ $$ HGf
        ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`): none but for a lease-primary claim
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
        · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by rw [hk]; decide)]; itrivial
        ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
        · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by rw [hk]; decide)]; itrivial
        wp_apply Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA fv.lg e m ua fv.w true E wn
          iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
          iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
          iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
          _ _ U (kvClaim γr.kv A) (ccOk_false_nc (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide)) $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
            ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr, %Hstep0, HRes, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
          iframe Hcpq
          ipureintro; exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
            fun _ => cmpAdmit_of_entry γr.kv A m rq x.log Hxl' Htyp hdata hdec Hcl,
            apply.dispatchModeOk_nonKV (by rw [hk]; rfl) (by rw [hk]; decide),
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
            ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
              rw [backendStep_keep rq x.log oc hkv' hnl.2 hb, hkeepM]), Hwn.1⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hcp.1.1]; decide))
        replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
        have hkeep := applyStep_cmp rq hcp true x x' out Hstep0.1
        have hc' := hkeep.1
        have hmod : (sa, x'.log, kvLeases γr.kv A) =
            kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hkeepM, hkeep.2]
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (by unfold apply.authKVKind; rw [hk]; rfl)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hcp.1.1]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hcp.1.1 (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ hnl.2 $$ [$HLt $HRS]
        ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (fun h => absurd h hnl.1) HUok $$ HEv
        ihave HRS := srvRestM_applyP E γr A m rq true x x' out f Htyp hdata hdec HkA.2
          hpC Hstep0.1 Hfb $$ [HLt HRS HEv]
        · iframe HGI HRq HLt HRS HEv
          isplitl []
          · iapply grantReqA_nonGrant E rq true out hnl.1
          ipureintro; exact Hgo
        ihave HAu := authnArM_of_ne true E ar rq out (by rw [hk]; decide)
        ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        tail_on sa (kvLeases γr.kv A) (hidE (by rw [hkeepM]))
      · -- an auth query (#102 item 5): the auth state kept, its answer handed to the waiter
        have hgate : E.adminGate := by
          cases hau : γr.kv.au
          · have h := Hoff0 hau m (List.mem_append_right A (List.mem_singleton_self m)) Htyp hdata rq hdec
            rw [(authQueryOk_kinds rq hqr).2.2.2.2.1] at h; cases h
          · exact hlegacy hau
        query_arm (srvApi.srvChan γ ρ.lw) (fun _ => E.adminGate) apply.noRd bel (fun _ _ _ _ => pure_intro hgate)
          (hook_pre (fun _ : apply.Outcome => True) (fun _ => hidA) apply.noRd (.inr Hcep.2) hoth.2.2.2.2.1);
          (query_open (srvApi.srvChan γ ρ.lw)) =>
          (tail_on sa (kvLeases γr.kv A) hidA)
      · -- (auth-lease S3a2 §4) a request of the auth-on log at the lease mode: plain, or a leased put or
        -- transaction (`plainReqL`); the arms read only `kvCover`'s facts
        obtain ⟨-, hna, hpk⟩ := plainReqL_facts _ rq hpL
        have hcv := kvCover_of_plainReqL _ rq hpL
        have HnaK : apply.dispatchKind rq ≠ .alarm := kvCover_nonAlarm rq hcv
        have HchA := HchNA rq hdec HnaK
        have hnl : apply.dispatchKind rq ≠ .leaseGrant ∧ apply.dispatchKind rq ≠ .leaseRevoke := by
          have h := hcv; unfold kvCover at h
          constructor <;> intro hk <;> rw [hk] at h <;> exact h.elim
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_notPutget rq h hpk,
            not_authQueryOk_of_none (authQueryOf_none_of_putget rq hpk)⟩)
        ihave #Hgpq := srvGrantIf_perm E rq (fun h => absurd h hnl.1) $$ HGI
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        by_cases hkv : apply.isKVKind (apply.dispatchKind rq) = true
        · -- a KV request: the latest-state triple (`kvSpecL`), the verdict at the row's history
          ihave Hrv : apply.revokeOwn E rq $$ []
          · rw [apply.revokeOwn_nonRevoke E rq (fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv)]
            itrivial
          icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf,
            #Hlend, #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
          ihave ⟨%stl', #Hasf', #HUK⟩ := srvUberOn_kv_win s E wn γa ua hM T $$ []
          · iframe Huon Hb
          icombine Hasf Hasf' gives %Hst
          have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
          subst Hst'
          ihave ⟨HL, HLback⟩ := auth.ownFuT_lend stl γa hs $$ [Hfu Htie]
          · iframe Hfu Htie
          -- (the auth-on snapshot plan's Prove step) the checks take the write token too
          ihave HL : auth.latestResC stl (.on γa) T hs $$ [HL HT]
          · iunfold auth.latestResC; iframe HL; simp only [auth.authWHeldM]; iexact HT
          have hpK : plainReqL γr.kv.lm rq := by rw [hlmE]; exact hpL
          have hlmK : E.lg = false → γr.kv.lm = .none := fun hg => by
            rw [hlmE]; exact apply.AEnv.lm_of_lg_false hg
          -- the model's table is the server's live set when leases are granted (an empty raft prefix)
          have hTids : E.lg = true →
              (kvLeases γr.kv A).ids = srvIds E (appliedTableM γr A).ids := fun hg => by
            rw [srvIds_lg E _ hg, appliedTableM_true, hpreE, List.nil_append]
          have hidX : apply.closeOk x.chain rq x.log E.lg (srvIds E (appliedTableM γr A).ids)
              (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) x.log →
              kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
            rintro ⟨oc, -, hX, -, hl⟩
            exact hidE ((kv_log_capLT γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK E.authMode γa hM
                E.lg _ hlmK hTids hs Hhl Hdet HxchC oc hX).symm.trans hl)
          hook_pre (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) hidX apply.bkRd (.inl rfl) (fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv)
          ihave #HcpW : apply.certPreVW true E x.chain rq x.log
              (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) $$ []
          · iapply certPreVW_of_log E γr.raft γr.kv HNx x.chain rq x.log _ _ (fun oc hX => kv_log_capLT γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK E.authMode γa hM
                E.lg _ hlmK hTids hs Hhl Hdet HxchC oc hX)
            isplitl []
            · iexact Hkc
            · iexact HnxE
          ihave #HcpW := apply.certPreVW_guard (kvClaim γr.kv A) true E x.chain rq x.log _ $$ HcpW
          ihave HKV := applyKV_kvOwnPre true E wn ua x (srvIds E (appliedTableM γr A).ids)
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [HKV Hhk Hst Happ Hrtm Hbe HlhB HubB]
          · iframe HKV Hhk Hst Happ Hrtm Hbe HlhB HubB HcpT
            isplitr; · ipureintro; exact hpre
            iunfold apply.revokeTransfer
            iintro %h
            have hnr : apply.dispatchKind rq ≠ .leaseRevoke := fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv
            exact absurd h.2.1 hnr
          (try wp_auto)
          wp_apply Apply_kvSpecL_win hK fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ (.quota .backend) (auth.latestResC stl (.on γa) T) hs _
            (kvClaim γr.kv A) (nsAt γr.kv A) $$ [Hclh Hlro HKV Htt HRD HFSE HSpT HRS HLt Hrv HL] as %ar %id
              ⟨Hclh, Hlro, Htt, Hrt, HRD, HFS, -, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HRS, -, %Hstep0,
                HRes, -, HL, %HXo, %HXe, #HpW, #Hdel⟩
          · simp only [↓reduceIte]
            iframe HUK Hwok' HRD He HKV Htt HcpW HFSE HSpT HRS HLt Hrv HL Hclh Hlro
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe HcF
            isplitr
            · ipureintro; exact ⟨hdecL, hid, apply.rqOk_kv _ _ _ _ hkv hrq', HaOn ▸ hdk⟩
            ipureintro
            refine ⟨⟨fun hlg _ hcf ⟨oc, hX, hne⟩ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc' hb he => by
              have h1 : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log oc' := by
                have := kvOutL_of_pass _ hs _ _ rq x.log oc oc' hX hne (Or.inl hb); rwa [hM] at this
              exact kv_log_free γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK γa hs Hhl
                Hdet HxchC oc' hcf h1 (Or.inr (by rw [hTids hlg]; exact he))), Hwn.1⟩,
              by rw [HxchC, hAuthOn], apply.authKVKind_of_isKVKind _ hkv,
              fun _ h _ => by rw [h] at hkv; simp [apply.isKVKind] at hkv⟩
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          have hnr : apply.dispatchKind rq ≠ .leaseRevoke := fun h => by
            rw [h] at hkv; simp [apply.isKVKind] at hkv
          irevert HLt HRS
          rw [apply.revokeIdsA_nonRevoke _ _ _ _ hnr, apply.revokeRestA_nonRevoke _ _ _ _ _ hnr]
          iintro HLt HRS
          have HnSk0 : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := apply.not_claimSkips_kind hnr
          have HXo' : ∀ o b, out = .dispatched o b → apply.capOut (nsAt γr.kv A) rq (apply.kvOutL (.on γa) hs
              (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log) o := by
            intro o b h; refine apply.capOut_mono (fun _ hx => ?_) (HXo o b h rfl)
            have := apply.kvOutL_of_Cl HnSk0 hx; rwa [hM] at this
          -- (S3a2) the outcome lease-exact at the model's table unless plain (`E.lg = false`: lease mode `none`)
          have HXL : ∀ o b, out = .dispatched o b → apply.capOut (nsAt γr.kv A) rq (apply.kvOutL (.on γa) hs
              (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log) o ∧
                (plainCover rq ∨ apply.leaseExactL (kvLeases γr.kv A).ids rq x.log o) := by
            intro o b h
            refine ⟨HXo' o b h, ?_⟩
            cases hg : E.lg
            · left
              have hp0 : plainReqL .none rq := by rw [← hlmK hg]; exact hpK
              exact ((plainReqL_none rq).1 hp0).1
            · right; rw [hTids hg]; exact HXe o b h rfl hg
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (fun hk => by unfold kvCover at hcv; rw [hk] at hcv; exact hcv.elim))
          replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2
          obtain ⟨hc', hmod⟩ := kvOn_after_cap γr.kv A γr.kv.lm sa _ x x' m rq out Htyp hdata hdec hv hna hkv hpK
            γa hs Hhl Hdet HxchC Hstep0.1 HXL
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_of_capOut (nsAt γr.kv A) γa hs sa Hhl rq x.log _ out HXo' (fun o b h => (HXL o b h).2)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_of_why E.authMode γa hM hs sa Hhl ar rq x.log out (fun b h => by
              have h' := HXo' _ b h
              unfold apply.capOut at h'
              split at h'
              · cases h'
              · exact h')) $$ HpW
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_putget rq hpk))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          iunfold auth.latestResC at HL
          icases HL with ⟨HL, HT⟩
          simp only [auth.authWHeldM]
          ihave ⟨Hfu, Htie'⟩ := HLback $$ HL
          ihave HAR := Hcl $$ %hs %sa Hfu Htie' %Hhl HT Htp
          ihave HFS : srvFS s $$ [HFS]
          · rw [← HEo.1]; iexact HFS
          ihave HEv := srvEver_snoc E A m $$ HEv
          ihave HRS := srvRestM_applyP0 E γr A m rq true x x' out f Htyp hdata hdec HkA.2
            (Or.inr hcv) Hstep0.1 Hfb $$ [HLt HRS HEv]
          · iframe HGI HRq HLt HRS HEv
          ihave HAu : authnArM true E ar rq out $$ []
          · iapply (authnArM_of_ne true E ar rq out (by intro h; rw [h] at hpk; simp [putgetKind] at hpk))
          ihave HGA0 := grantArM_not_grantW E ar rq out hnl.1
          ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out hnl.2 HnaK
          tail_on sa (kvLeases γr.kv A) (hidE (by rw [← hmod]; exact Hne.1))
        · -- a cluster request: `apply.Apply`, the log kept
          have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by simpa using hkv
          have hp : plainCover rq := by
            rcases plainReqL_cases _ rq hpL with h | h
            · exact h.1
            · exfalso; rcases h with h | h <;> rw [h] at hkv' <;> simp [apply.isKVKind] at hkv'
          obtain ⟨hw, hfl⟩ := putget_nonKV _ hpk hkv'
          have hkeepM := kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna hw
          hook_pre (fun _ : apply.Outcome => True) (fun _ => hidE (by rw [hkeepM])) apply.bkRd (.inl rfl) (kvCover_nonLP rq hcv)
          ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
          · simp only [apply.certPreV, ↓reduceIte]
            iapply kv_certPre_keep E γr.raft γr.kv HNx x.chain rq x.log hp hw
            have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
            iapply nxPair_withEq E _ _ hl0 $$ HnxE
            irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
          (try wp_auto)
          ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
          have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
            hdata hdec
          ihave Hrv : apply.revokeOwn E rq $$ []
          · rw [apply.revokeOwn_nonRevoke E rq (by first | exact plainOrCmpG_rev _ rq (Hpl rq hdata hdec) | exact plainOrCmpG_rev .none rq (Or.inl (Or.inl hp)))]; itrivial
          ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPreN E A rq (plainOrCmp_nonLease rq (Or.inl hp)).1 $$ HEv
          ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (plainCover_nonCmp rq hp)
          ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
          ihave #HGf := apply.v3Gate true _ $$ HGf
          ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
          -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
          ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
          -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`): none but for a lease-primary claim
          -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
          ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
          · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by intro h; rw [h] at hpk; simp [putgetKind] at hpk)]; itrivial
          ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
          · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by intro h; rw [h] at hpk; simp [putgetKind] at hpk)]; itrivial
          -- (D67 lead 24; codex-1 #92 7687190715) `ccOk false`: the default writer's `PrB` (`srvBeHooked_prB` at `PrW = True`)
          ihave #HbhC : srvBeHooked s γ ci γr.raft.raft.cl E (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
          · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
          ihave %HPrB := srvBeHooked_prB $$ HbhC
          wp_apply Apply_specRec_win (Ch := srvApi.srvChan γ ρ.lw) hA fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ _ U (kvClaim γr.kv A) ⟨fun h => absurd h (by decide), fun _ _ _ => ⟨HPrB, fun hn => absurd hn (plainOrCmp_nonLease rq (Or.inl hp)).2⟩⟩ $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
              ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr, %Hstep0, HRes, -, #Hdel⟩
          · simp only [↓reduceIte]
            iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
            iframe Hcpq
            ipureintro; exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk, fun _ => apply.cmpAdmit_nonCmp _ _ (plainCover_nonCmp rq hp),
              apply.dispatchModeOk_nonKV hkv' (plainOrCmp_nonLease rq (Or.inl hp)).2, apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
              ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
                rw [backendStep_keep rq x.log oc hkv' (plainOrCmp_nonLease rq (Or.inl hp)).2 hb, hkeepM]), Hwn.1⟩⟩
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (fun hk => hw (by rw [hk]; simp [writeKind])))
          replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
          have hkeep := applyStep_keep rq true x x' out hp hw Hstep0.1
          have hc' := hkeep.2
          have hmod : (sa, x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
            rw [hkeepM, hkeep.1]
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_nonAuthKV sa x.log _ rq out (by
              unfold apply.authKVKind; rw [hkv']
              have hk := hpk; unfold putgetKind at hk
              rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> rfl)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_nonPut ar rq sa out (fun h => by rw [h] at hkv'; simp [apply.isKVKind] at hkv'))
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_putget rq hpk))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          ihave HFS : srvFS s $$ [HFS]
          · rw [← HEo.1]; iexact HFS
          ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by first | exact plainOrCmpG_rev _ rq (Hpl rq hdata hdec) | exact plainOrCmpG_rev .none rq (Or.inl (Or.inl hp))) $$ [$HLt $HRS]
          ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (fun hk => absurd hk (plainOrCmp_nonLease rq (Or.inl hp)).1) HUok $$ HEv
          ihave HRS := srvRestM_applyP E γr A m rq true x x' out f Htyp hdata hdec HkA.2
            (Or.inl hp) Hstep0.1 Hfb $$ [HLt HRS HEv]
          · iframe HGI HRq HLt HRS HEv
            isplitl []
            · iapply grantReqA_nonGrant E rq true out (plainOrCmp_nonLease rq (Or.inl hp)).1
            ipureintro; exact Hgo
          ihave HAu : authnArM true E ar rq out $$ []
          · iapply (authnArM_of_ne true E ar rq out (by intro h; rw [h] at hpk; simp [putgetKind] at hpk))
          ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
          ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
          tail_on sa (kvLeases γr.kv A) (hidE (by rw [hkeepM]))
      · -- an admin request: the auth row's admin steps (`adminEntryOn`)
        have HnaK : apply.dispatchKind rq ≠ .alarm := adminKindOk_nonAlarm rq hadm
        have HchA := HchNA rq hdec HnaK
        by_cases hka : apply.dispatchKind rq = .authenticate
        · -- (C1's A2) an `Authenticate`: the right to its token minted at the consistent index
          -- the backend reads, `ciEff γ st.k` (`srvTokRights_next`); its response (A3) dropped
          have hna : apply.needAdminPermission rq = false := by
            have h := hadm; unfold apply.adminKindOk at h; rw [hka] at h; exact h.1
          obtain ⟨am, ham⟩ := Option.isSome_iff_exists.mp (apply.dispatchKind_authenticate rq hka)
          -- the right to the token `<prefix>.<ci>` at the consistent index the backend reads
          icases HtokA with ⟨-, Hmint⟩
          ihave Hm := Hmint $$ %γa %am.simpleToken %am.name []
          · ipureintro; exact hM
          imod Hm $$ [] with ⟨Htok, Hfr⟩
          · iunfold tokOrigin
            iexists A, m, rq, am, ciEff γ st.k
            isplitr
            · iexact HAm
            ipureintro; exact ⟨Htyp, hdata, hdec, ham, Hcep.1, Hcep.2, rfl, rfl⟩
          ihave #HSpA : apply.ciSplitAt E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
                uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
              (ciEff γ st.k) $$ []
          · iunfold apply.ciSplitAt
            iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
            iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt)
            iframe Hst' Hbe' Hrtm'
            isplitr
            · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
            iintro ⟨Hst', Hbe', Hrtm'⟩
            iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
            ipureintro; exact Hf'
          obtain ⟨hkv', hfl⟩ := adminKindOk_kinds rq hadm
          have hidA : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := hidE (by
            rw [kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna
              (by rw [hka]; simp [writeKind])] <;> rfl)
          -- (D67 lead 5) `Authenticate`'s chain takes any lent read
          hook_pre (fun _ : apply.Outcome => True) (fun _ => hidA) apply.bkRd (.inl rfl) (adminKindOk_nonLP rq hadm)
          icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
            #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
          ihave Hx := apply.adminExtra_authenticate E γa rq hs _ am (ciEff γ st.k) hka ham Hcep.2 $$ [HSpA Hfr]
          · iframe HSpA Hfr
          ihave #HUA := srvUberOn_adm_win s E wn γa ua stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
          · iframe Huon Hb Hasf Hwbc
            iexact Hsteps
          (try wp_auto)
          wp_apply adminEntryOn_win hAd E.adminGate fv.lg e m ua fv.w true E wn
              iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
                ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                  uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
              iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
                ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
              iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
                applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
              (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot γa stl
              bel T Pk Wb sa _ hs (srvIds E (appliedTableM γr A).ids) apply.bkRd _ hM hns HPk $$ [Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD Hfu Htie HT Htp HRS Hlc Hawt Hhk Hx]
              as %ar %id ⟨HRD, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, %Hstep0, HRes, #Hdel, -,
                HRS, HT, Htp, %hs', %sa', Hfu, Htie, %Hsa', Hout, #HtA0, HAu0⟩
          · simp only [↓reduceIte]
            iframe HUA Hwok' HRD He HKV Htt HT Htp Hlend HRS Hlc Hawt Hhk
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
            isplitr
            · ipureintro; exact hpre
            isplitr
            · ipureintro; exact ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, (fun h => absurd (hna.symm.trans h) (by decide)), fun h => absurd (hna.symm.trans h) (by decide)⟩
            isplitr
            · ipureintro; exact Hchd
            isplitl [Hfu Htie]
            · iframe Hfu Htie; ipureintro; exact Hhl
            iunfold apply.adminExtraG; iintro -; iexact Hx
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          obtain ⟨Hstep, hl', hc'⟩ := Hstep0
          have Hstep0 : apply.applyStep rq true x x' out ∧ apply.applyFloorOk rq true F x.log out :=
            ⟨Hstep, applyFloorOk_nonFloor rq true F x.log out hfl⟩
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true :=
            apply.not_claimSkips_kind (adminKindOk_nonRevoke rq hadm)
          have hR : adminStateR rq sa sa' := by simpa using Hsa'.2
          have hsa : sa' = sa := by
            unfold adminStateR at hR; rw [hka] at hR; split at hR <;> exact hR
          subst sa'
          have hw : ¬ writeKind (apply.dispatchKind rq) := by rw [hka]; simp [writeKind]
          have hmod : (sa, x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
            rw [hl', kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna hw]
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_nonAuthKV sa x.log _ rq out (adminKindOk_nonAuthKV rq hadm)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_nonPut ar rq sa out (by rw [hka]; decide))
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hka (by decide)))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          ihave HAR := Hcl $$ %hs' %sa Hfu Htie %Hsa'.1 HT Htp
          ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HRS HLt HEv]
          · iapply srvRestM_admin E γr A m rq Htyp hdata hdec hadm; iapply srvRestMB_close; iframe HLt HGI HRq HEv; iexists f; iframe HRS; ipureintro; exact Hfb
          -- (C1's A3) the response, for the waiter
          ihave HAu : authnArM true E ar rq out $$ [HAu0]
          · iapply (authnArM_of_on E γa ar rq out hM) $$ HAu0
          ihave HGA0 := grantArM_not_grantW E ar rq out (adminKindOk_nonGrant rq hadm)
          ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out (adminKindOk_nonRevoke rq hadm) HnaK
          ihave Hclh : apply.claimHalf E (apply.claimNext (kvClaim γr.kv A) rq true) $$ [Hclh]
          · rw [apply.claimNext_other (adminKindOk_nonPrimary rq hadm)]; iexact Hclh
          tail_on sa (kvLeases γr.kv A) hidA
        icases HtokA with ⟨Htok, -⟩
        have hna := adminKindOk_needAdmin rq hadm hka
        obtain ⟨hkv', hfl⟩ := adminKindOk_kinds rq hadm
        have hidA : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := hidE (by
          rw [kvEntryOn_admin γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv
            (adminDispatchKind_of_adminKindOk rq hadm hna)] <;> rfl)
        -- the auth store's write chain lends the hook no read (`noRd`): the consistent index is not 0 here (the bootstrap
        -- entries are applied), so the hook reads no backend
        hook_pre (fun _ : apply.Outcome => True) (fun _ => hidA) apply.noRd (.inr Hcep.2) (adminKindOk_nonLP rq hadm)
        icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
          #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        ihave #HUA := srvUberOn_adm_win s E wn γa ua stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
        · iframe Huon Hb Hasf Hwbc
          iexact Hsteps
        -- (H5) the cap raised to the log with `m`, and the step's cap permission
        have hsaA : kvAuth γr.kv A = sa := by
          unfold kvAuth; rw [← Hxl]
        have hdetA : authDet rq sa := Hdet Htyp hdata rq hdec hv hna
        iunfold auth.authOwnFu at Hfu
        icases Hfu with ⟨Hown, Hfuel⟩
        imod authHistTie_raise E γr γa A m rq hs sa
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            ⊤ hM Htyp hdata hdec hv hna hka hsaA hdetA Hhl (by simp) (by simp) $$ [Hown]
          with ⟨Hown, Hx⟩
        · try simp only [srvAuthSt0] at *
          iframe Htie0 HAm Hown
        ihave Hfu : auth.authOwnFu γa hs $$ [Hown Hfuel]
        · iunfold auth.authOwnFu; iframe Hown Hfuel
        (try wp_auto)
        wp_apply adminEntryOn_win hAd E.adminGate fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot γa stl
            bel T Pk Wb sa _ hs (srvIds E (appliedTableM γr A).ids) apply.noRd _ hM hns HPk $$ [Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD Hfu Htie HT Htp HRS Hlc Hawt Hhk Hx]
            as %ar %id ⟨HRD, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, %Hstep0, HRes, #Hdel, -,
              HRS, HT, Htp, %hs', %sa', Hfu, Htie, %Hsa', Hout, #HtA0, -⟩
        · simp only [↓reduceIte]
          iframe HUA Hwok' HRD He HKV Htt HT Htp Hlend HRS Hlc Hawt Hhk
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
          isplitr
          · ipureintro; exact hpre
          isplitr
          · ipureintro; exact ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, adminGate_of_noAdmin Hgate (fun hau => Hna0 hau m (List.mem_append_right A (List.mem_singleton_self m)) Htyp hdata rq hdec) hadm, fun _ => by first | rfl | trivial⟩
          isplitr
          · ipureintro; exact Hchd
          isplitl [Hfu Htie]
          · iframe Hfu Htie; ipureintro; exact Hhl
          iexact Hx
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        obtain ⟨Hstep, hl', hc'⟩ := Hstep0
        have Hstep0 : apply.applyStep rq true x x' out ∧ apply.applyFloorOk rq true F x.log out :=
          ⟨Hstep, applyFloorOk_nonFloor rq true F x.log out hfl⟩
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true :=
          apply.not_claimSkips_kind (adminKindOk_nonRevoke rq hadm)
        have hR : adminStateR rq sa sa' := by simpa using Hsa'.2
        have hmod : (sa', x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hl']
          exact outcomeOn_eq γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) (sa', x.log, kvLeases γr.kv A) m Hdet
            (outcomeOn_of_adminStateR γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq sa' Htyp hdata hdec hv (adminDispatchKind_of_adminKindOk rq hadm hna) hR)
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (adminKindOk_nonAuthKV rq hadm)
        -- (E3x) the result's tie at the model's step
        have hsa : sa' = adminNext rq sa :=
          (Prod.mk.inj (hmod.trans (kvEntryOn_admin γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata
            hdec hv (adminDispatchKind_of_adminKindOk rq hadm hna)))).1
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (fun h => by have hn := adminKindOk_nonAuthKV rq hadm; rw [h] at hn; exact absurd hn (by decide)))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_admin rq hadm))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · rw [← hsa]; iexact HtA0
        ihave HAR := Hcl $$ %hs' %sa' Hfu Htie %Hsa'.1 HT Htp
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HRS HLt HEv]
        · iapply srvRestM_admin E γr A m rq Htyp hdata hdec hadm; iapply srvRestMB_close; iframe HLt HGI HRq HEv; iexists f; iframe HRS; ipureintro; exact Hfb
        ihave HAu : authnArM true E ar rq out $$ []
        · iapply (authnArM_of_ne true E ar rq out hka)
        ihave HGA0 := grantArM_not_grantW E ar rq out (adminKindOk_nonGrant rq hadm)
        ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out (adminKindOk_nonRevoke rq hadm) HnaK
        ihave Hclh : apply.claimHalf E (apply.claimNext (kvClaim γr.kv A) rq true) $$ [Hclh]
        · rw [apply.claimNext_other (adminKindOk_nonPrimary rq hadm)]; iexact Hclh
        tail_on sa' (kvLeases γr.kv A) hidA



/-- Only revocable logs contain a revocation that a claim can mask. -/
theorem revokeSkipped_nonRevocable {c₀ c : w64} {m : EntryModel} {lm : lease.Mode}
    (hlm : lm ≠ .revocable) (hpe : plainEntryOn lm m) (hrs : revokeSkipped c₀ c m) : False := by
  obtain ⟨ht, hd, -, rq, hdec, hk, -⟩ := hrs
  rcases hpe ht hd rq hdec with ((hpL | hg | hr | hp | haGet) | ⟨hadm, -⟩) | hcp | hqr
  · have h := kvCover_of_plainReqL _ rq hpL
    unfold kvCover at h; rw [hk] at h; exact h.elim
  · have h := hg.2.1
    rw [hk] at h; cases h
  · exact hlm hr.1
  · have h : apply.dispatchKind rq = .leasePrimary := hp.1
    rw [hk] at h; cases h
  · rw [haGet.1] at hk; cases hk
  · unfold apply.adminKindOk at hadm; rw [hk] at hadm; exact hadm
  · have h := hcp.1.1
    rw [hk] at h; cases h
  · exact absurd hk (authQueryOk_other rq hqr).2.2.2.1

set_option maxHeartbeats 5200000 in
/-- Normal entries at the installed writer. The guarded admin path can
lend the writer's read while keeping all writes in one batch session. -/
theorem EtcdServer.applyEntryNormal.wp_proofOnG [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hN : notify.Notifier.Notify.spec (GF := GF) (hG := hG))
    (hL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hE : config.ServerConfig.ElectionTimeout.spec (GF := GF) (hG := hG))
    (hA0 : apply.Apply.spec (GF := GF) (hG := hG))
    (hUb : apply.uberApplier.Apply.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZI : zap.Int64.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hQ : queryEntryOn.spec (GF := GF) (hG := hG))
    (hQL : apply.authQueryLaws (GF := GF) (hG := hG))
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (nops : NormalLinkOps (GF := GF) links qo loan)
    (cops : NormalClusterOps (GF := GF) links prs qo loan)
    (hskip0 : ∀ (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
      (k0 : Nat) (A : List EntryModel) (m : EntryModel), s.pending = false → i = s.p + 1 → uint.Z s.p < uint.Z i →
      uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i → m.typ = W32 0 → m.data = [] →
      inv applyN (consInv (GF := GF) γ TRow.triv (links γr k0 γw)) ⊢ srvLatePub γw γr E -∗
        srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i })
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7705547907) the data family's claim-write law, for the lease-primary close (`lpCl_link`)
    (claimGuard : IProp GF := iprop(True))
    (hguard : ∀ cl i t rt, iprop(□ Tripc cl i t rt) ⊢ □ claimGuard := by intros; iintro -; imodintro; itrivial)
    (hTMc : ∀ cl, tmClaimLaw (GF := GF) (TMsc cl) claimGuard := by exact fun cl => metaTMR_claimLaw cl)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h)
    (hcmp : NormalCmpOps links qo Tripc HkSp (fun γ lw => { srvApi.srvChan γ lw with loan := loan }))
    (hkit : loan = true → uberKitM (GF := GF) (hG := hG) := by intro h; cases h)
    (admins : Bool := false)
    (hadmOps : admins = true → NormalAdminOps (GF := GF) links prs qo Tripc HkSp := by intro h; cases h)
    (grants : Bool := false)
    (hgrant : grants = true → EtcdServer.applyEntryNormal.specGrant (GF := GF) (hG := hG)
      links prs qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := loan })
      (grantSite := fun _ _ => iprop(True)) := by intro h; cases h)
    (revokes : Bool := false)
    (hrevoke : revokes = true → EtcdServer.applyEntryNormal.specRevoke (GF := GF) (hG := hG)
      links prs qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := loan }) := by intro h; cases h)
    (hmasked : revokes = true → NormalMaskedOps (GF := GF) links qo loan := by intro h; cases h)
    (tk : Option (ApplyLeaseTicket GF) := none)
    (hprimary : revokes = true → NormalPrimaryOps tk links prs qo CIPc HkSp TMsc TMsch := by intro h; cases h) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) (tk := tk) links prs
      (if admins then (if grants then (if revokes then fun _ => True else fun r => r.kv.lm ≠ .revocable) else fun r => r.kv.lm = .none)
        else stageNames) (fun _ _ => True)
      qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := loan }) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt0 hbt hP hFm
  have hlm : (γr.kv.lm = .revocable → revokes = true) ∧ (γr.kv.lm ≠ .none → grants = true) := by
    split at hP
    · split at hP
      · split at hP
        · exact ⟨fun _ => ‹revokes = true›, fun _ => ‹grants = true›⟩
        · exact ⟨fun h => (hP h).elim, fun _ => ‹grants = true›⟩
      · exact ⟨fun h => absurd (hP.symm.trans h) (by decide), fun h => (h hP).elim⟩
    · exact ⟨fun h => absurd (hP.1.symm.trans h) (by decide), fun h => (h hP.1).elim⟩
  have adminOps (hau : γr.kv.au = true) : NormalAdminOps (GF := GF) links prs qo Tripc HkSp := by
    split at hP
    · exact hadmOps ‹admins = true›
    · exact absurd (hP.2.symm.trans hau) Bool.false_ne_true
  have hD := fun hau => (adminOps hau).dispatch
  have hApplyL : γr.kv.au = true → apply.authApplierV3.Apply.specL (GF := GF) (hG := hG) := by
    intro hau
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := (adminOps hau).kit
    exact h
  have hApply : γr.kv.au = true → apply.applierV3backend.Apply.spec (GF := GF) (hG := hG) := by
    intro hau
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := (adminOps hau).kit
    exact h
  have hA := apply.Apply.spec_rec hA0 hUb
  have hK := apply.Apply.wp_kvL hA0
  have hAd := apply_admin_entry_on (apply.Apply.wp_adminL hA0)
  have hGI := wp_entryAt_GetIndex hGI
  have hGT := wp_entryAt_GetTerm hGT
  cases v3
  · -- (R2d'a, Q23 (a)) a replay: v2-only, the rest buckets at the backend's log
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨Hrtm, #Hsup, #Hsrv, #Hewo, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, #Hcm, HRS, #HA0, %HmA,
      %Hpo⟩
    obtain ⟨Hp, Hok, Htyp, Hci, Hrb, Hxch, Hmem⟩ := Hpo
    have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
    wp_apply wp_with_defer as %defer defer
    ihave #HsrvL := Hsrv
    iunfold isServerM at Hsrv
    icases Hsrv with ⟨%Hrd, #Hsci, -, ⟨%fv, #Hfv⟩, #Hat, #Hgen, -⟩
    ihave #Hat' := Hat
    iunfold srvAtomicsM at Hat'
    icases Hat' with ⟨-, -, #Hkvi⟩
    ihave #Huon := srvKVInvsM_uberOn _ _ _ $$ Hkvi
    ihave #Hkvi : srvKVInvs E γr $$ []
    · iapply srvKVInvsM_true; iexact Hkvi
    ihave #Hkvi' := Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨#HkI, -, #HrI, #Htie0, #HsI, %Hktie, %HNx, %Hrows, -, %Hgate⟩
    have HwOk := Hktie.1
    have ⟨hNxP, hNxT, hCpP, hCpT⟩ := HwOk
    -- the committed entry's shape (the KV invariant's, `kv_log_plain_on`)
    imod kv_log_plain_on γr.raft γr.kv A₀ $$ HkI HrI HA0 with %Hpc0
    -- (D11 (β′), ledger amendment 2) no admin entry with auth off (lemma (i)), for the admin gate
    imod kv_log_noAdmin_off γr.raft γr.kv A₀ $$ HkI HrI HA0 with %Hoff0
    have Hna0 := fun hau m hm ht hd rq hdec => authOffKind_admin (Hoff0 hau m hm ht hd rq hdec)
    -- (auth-lease S3a rev 7) the entry at the environment's lease mode (`srvKVInvs`'s `lm = E.lm`)
    have Hpe : plainEntryOn E.lm m := by
      obtain ⟨hlmE, -⟩ := Hrows; have h := Hpc0.1 m HmA; rw [hlmE] at h; exact h
    -- (#89 P3, G-T5) the start chain, or the capped one over it
    have Hch : x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn) := by
      have h := Hxch; rw [Hpc0.2.2] at h; rw [hAuthOn]; exact h
    imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait x sa (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } $$ Hkvi HKV with
      ⟨HKV, #Hcx, -, -, %Hwf⟩
    icases srvApplyKVOn_authOn s E ρ.wait x sa (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } $$ HKV with ⟨HKV, %HaOn⟩
    iunfold srvFieldsAtM at Hfv
    icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
      #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
    ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
    ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
    ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
    · iPkgInit
    iunfold lessorOk at Hlok
    icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
    wp_auto
    wp_if_destruct
    · -- no data: the first commit's notice, the lessor's promotion at a leader
      have hnil : m.data = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
      ihave HKV : iprop(∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } ∗
          ⌜entryStep (W64 0) m false x x' out⌝) $$ [HKV]
      · iexists x, apply.ApplyOut.skipped
        iframe HKV
        ipureintro; unfold entryStep; rw [ite_eq_left hnil]; exact ⟨rfl, rfl⟩
      ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS]
      · rw [restEntryV2_nodata m r Htyp hnil]; iexact HRS
      wp_apply hN fv.firstCommit
      · iexact Hnot
      (try wp_auto)
      iapply HΦ
      iframe Hbe Hrtm Hst Hlr Hgr Hmr HFS HKV HRS
    · -- data: the applier, v2-only
      have hdata : m.data ≠ [] := by
        intro h; apply Hif
        have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
        have h2 := Hdlen.2
        have h1' : (sint.Z d.len).toNat = 0 := h1.symm
        have h3 : sint.Z d.len = 0 := by omega
        word
      obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
      have hdec := hdecL.1
      iunfold srvApplyKVOn at HKV
      icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩,
        Hrdat⟩
      icombine Hw Hw' gives %Hweq
      subst Hweq
      iunfold srvApplyKVW at HKV
      icases HKV with ⟨%wn, %Hwn, HKV⟩
      -- the rest buckets at the backend's table: `apply.Apply`'s image, half and ids
      iunfold srvRestRpM at HRS
      icases HRS with ⟨HRS, Hclh, Htag⟩
      ihave ⟨HRS, HEv⟩ := (srvRestRpMB_eq_at E γr A₀ r).1 $$ HRS
      ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq⟩ := (srvRestAt_open E _ _).1 $$ HRS
      ihave ⟨%U, HEv, %HUok⟩ := srvEver_open E A₀ $$ HEv
      -- (strict M1) the tie's backend's tokens, the thread's token
      icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, HplB, Hrt, HlhB0, HubB0, Hq, Hbo⟩
      -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
      ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
      ihave Hwt := srvWT_at E dB Hd $$ Hwt
      ihave Htk := bkToks_srv (hloan := by simp [apply.cmpLoanRev]) (BLf := apply.bkRd) (hnl := fun h => by cases h) (cl := srvClaimM γr A₀) (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) (c := x.chain) (rq := rq) (log := x.log) false E dB Hd (srvIds E (appliedTableM γr A₀).ids) (fun _ => True) iprop(True) iprop(True) iprop(True)
        $$ [Hwt Hrt]
      · iframe Hwt Hrt; simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
      · iunfold apply.applyTok; iexact Hmr
      -- (N3 3a-ii) a compaction (in the compaction mode) joins the generic arm (`plainOrCmpG_of_cmpOn`)
      have hgen : (((plainOrCmpG E.lm rq ∨ kvCover rq) ∨ alarmPropOk rq) ∧ ¬ apply.adminKindOk rq) ∨
          (apply.adminKindOk rq ∧ apply.noSideEffect rq = false) ∨ apply.authQueryOk rq := by
        rcases Hpe Htyp hdata rq hdec with (hpl0 | hadm) | hcp | hqr
        · exact Or.inl (plainOrCmpG_of_entryOn E.lm rq hpl0)
        · exact Or.inr (Or.inl hadm)
        · exact Or.inl ⟨Or.inl (plainOrCmpG_of_cmpOn E.lm rq hcp).1, (plainOrCmpG_of_cmpOn E.lm rq hcp).2⟩
        · exact Or.inr (Or.inr hqr)
      rcases hgen with ⟨hpl, hnadm⟩ | ⟨hadm, hns⟩ | hqr
      · -- a plain request, a grant, a revocation or a compaction: `apply.Apply`, nothing written
        have hrq' : apply.rqOk E.lm x.log rq := hrq.resolve_right (not_or.2 ⟨hnadm, not_authQueryOk_of_none (authQueryOf_none_of_plainG E.lm rq hpl)⟩)
        ihave #Hcp : apply.certPreV false E x.chain rq x.log $$ []
        · simp only [apply.certPreV, Bool.false_eq_true, ↓reduceIte]; itrivial
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave HSpF : iprop(if false = true then apply.ciSplit E iprop(True) else iprop(True)) $$ []
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        ihave #HGf : iprop(□ (⌜false = true⌝ → apply.grantFresh E rq U)) $$ []
        · iintro !> %h; cases h
        ihave #Hgpq : iprop(□ (⌜false = true⌝ → apply.grantPermRq E rq)) $$ []
        · iintro !> %h; cases h
        ihave #Hcpq : iprop(□ (⌜false = true⌝ → apply.cmpPermRq E rq)) $$ []
        · iintro !> %h; cases h
        iapply wp_fupd
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr : apply.restReqOk false rq r := by
          refine ⟨?_, fun _ hk => ?_⟩
          rotate_left
          · obtain ⟨v, hv⟩ := apply.clusterVersionSet_of_kind hk
            exact Hmem.2 hdata rq v hdec hv
          intro hk a ha'
          have hin := ((Hat Htyp hdata rq hdec) hk) a ha'
          have hin' : a.memberID ∈ γr.raft.raft.cfg := by rw [← Hrd]; exact hin
          exact Hmem.1 _ hin'
        ihave ⟨Hrv, Hrdb⟩ := revokeOwn_take3 E rq hpl $$ [Hrdat]
        · iframe Hrdat HGI
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (srvClaimM γr A₀) false (by intro h; cases h) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) no claim evidence without `v3`
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (srvClaimM γr A₀) (srvIds E (appliedTableM γr A₀).ids) false $$ []
        · rw [apply.grantEv_v2]; itrivial
        ihave Hle : apply.lpEv E rq (srvClaimM γr A₀) (srvIds E (appliedTableM γr A₀).ids) false
            iprop(True) $$ []
        · rw [apply.lpEv_v2]; itrivial
        wp_apply Apply_specRec_win (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hA fv.lg e m ua fv.w false E wn iprop(True) iprop(True) iprop(True) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) none x.log
          _ _ U (srvClaimM γr A₀) ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ $$ [HKV Htk Htt HRD HFSE HSpF HRS HLt HEv Hrv Hclh Hlro Hlw Hle Hge]
          as %ar %id ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, -, %Hid, %x', %out, HKV, -, HLt, HEv, Hrv, HRS, %Hgo,
            -, -, %Hstep0, -, -, -⟩
        · iframe Happl Hwok' HRD He HKV Htk Htt Hcp HFSE HSpF HRS HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · simp only [waitRegdOpt]; itrivial
          simp only [Bool.false_eq_true, ↓reduceIte]
          isplitr
          · iexact Hlgnn
          iframe Hcx
          iframe Hcpq
          ipureintro
          exact ⟨⟨hdecL, hid, hrq', HaOn ▸ hdk, fun h => absurd h (by decide), apply.dispatchModeOk_false,
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_noV3 _ _⟩, ⟨fun _ h => absurd h (by decide), Hwn⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn $$ HKV
        replace Hstep0 := And.intro (apply.applyStep_of_Cl apply.not_claimSkips_false Hstep0.1) Hstep0.2.2
        have Hstep := Hstep0.1
        ihave Hrdat := Hrdb $$ Hrv
        ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
        ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
        ihave Hbo := Hbo $$ HplB Hrt HlhB0 HubB0 Hq
        iunfold apply.applyTok at Htt
        irename Htt => Hmr
        rw [(idsA_false rq out _).1, (idsA_false rq out U).2]
        icases HRS with ⟨%t, -, HRS⟩
        rw [restOutA_false E.lm rq x x' out _ t _ hpl Hstep,
          apply.restLeasesWith_comm (apply.restAfter rq false) (apply.restAfter_restGrantT rq false),
          ← restEntryV2_req m rq r Htyp hdata hdec]
        rw [apply.claimNext_false]
        ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS HLt HEv Hclh Htag]
        · iunfold srvRestRpM
          iframe Hclh Htag
          iapply (srvRestRpMB_eq_at E γr A₀ _).2
          isplitl [HRS HLt]
          · iapply (srvRestAt_open E _ _).2
            iexists f
            iframe HRS HLt HGI HRq
            ipureintro; exact Hfb
          iunfold srvEver; iexists U; iframe HEv; ipureintro; exact HUok
        tailR
      · -- A replay can check permission but cannot dispatch a write.
        icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
          #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        iapply wp_fupd
        (try wp_auto)
        wp_apply adminEntryReplay γr.kv.au hA0 hD hApplyL hApply s { srvApi.srvChan γ ρ.lw with loan := loan }
          fv.lg e m ua fv.w E wn iprop(True) iprop(True) iprop(True) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) none γa stl
          bel T Pk Wb sa _ hs (srvIds E (appliedTableM γr A₀).ids) apply.bkRd _ hM hns HPk $$ [HKV Htk Htt HRD Hfu Htie HT Htp HRS Hlc Hawt]
          as %ar %id ⟨HRD, Htt, Hrt, #Har, -, %Hid, %x', %out, HKV, %Hstep0, -, -, -, HRS, HT,
            Htp, %hs', %sa', Hfu, Htie, %Hsa', -, -, -⟩
        · iframe Hb Hasf Hwok' HRD He HKV Htk Htt HT Htp Hlend HRS Hlc Hawt
          isplitr
          · cases γr.kv.au
            · simp only [Bool.false_eq_true, ↓reduceIte]
              iapply srvUberOn_adm_winLoan (γA := γ) (lw := ρ.lw) loan hkit s E wn γa ua stl bel T Pk Wb hM HPk (G := E.adminGate)
              iframe Huon Papp Hb Hasf Hwbc
              iexact Hsteps
            · simp only [↓reduceIte]; itrivial
          isplitr
          · simp only [waitRegdOpt]; itrivial
          isplitr
          · iexact Hlgnn
          isplitr
          · ipureintro
            refine ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, ?_⟩
            intro hn
            cases hau : γr.kv.au
            · have hno := Hna0 hau m HmA Htyp hdata rq hdec
              rw [adminDispatchKind_of_adminKindOk rq hadm hn] at hno
              cases hno
            · rfl
          isplitr
          · ipureintro; exact Hch
          iframe Hfu Htie; ipureintro; exact Hhl
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn $$ HKV
        obtain ⟨Hstep, -, -⟩ := Hstep0
        ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
        ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
        ihave Hbo := Hbo $$ HplB Hrt HlhB0 HubB0 Hq
        iunfold apply.applyTok at Htt
        irename Htt => Hmr
        have hsa' : sa' = sa := by simpa using Hsa'.2
        ihave HAR := Hcl $$ %hs' %sa Hfu Htie %(by rw [← hsa']; exact Hsa'.1) HT Htp
        obtain ⟨h1, h2⟩ := adminKindOk_noCluster rq hadm
        have hR : restEntryV2 m r = r := by
          rw [restEntryV2_req m rq r Htyp hdata hdec, apply.restAfter_other rq _ _ h1 h2 (adminKindOk_nonAlarm rq hadm)]
        ihave HRS : srvRestRpM E γr A₀ (restEntryV2 m r) $$ [HRS HLt HEv Hclh Htag]
        · rw [hR]
          iunfold srvRestRpM
          iframe Hclh Htag
          iapply (srvRestRpMB_eq_at E γr A₀ _).2
          isplitl [HRS HLt]
          · iapply (srvRestAt_open E _ _).2
            iexists f
            iframe HRS HLt HGI HRq
            ipureintro; exact Hfb
          iunfold srvEver; iexists U; iframe HEv; ipureintro; exact HUok
        ihave HFS : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        tailR
      · -- an auth query at a replay: checked at most
        query_replay ({ srvApi.srvChan γ ρ.lw with loan := loan })
  simp only [↓reduceIte]
  by_cases hractive : revokes = true ∧ m.data ≠ [] ∧ ∃ rq : apply.IRRModel,
      apply.irrDecode m.data = some rq ∧ revokePropOk E.lm rq ∧ ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m
  · obtain ⟨hen, hd, rq, hdec, hrv, hn⟩ := hractive
    have hh := hrevoke hen s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hM hrt0 hbt hd rq hdec hrv hn
    cases tk
    · exact hh
    simp only [applyRights]
    iintro %Φ ⟨Hpkg, Hrtm, #Hsup, Hpre⟩ HΦ
    icases Hpre with ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,H17,H18,H19,H20,H21,H22,H23,H24,H25,H26,Htk⟩
    iapply hh $$ [-HΦ Htk] [HΦ Htk]
    · iframe; iframe #
    inext
    iintro ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9⟩
    iapply HΦ; iframe
  -- An active grant uses the installed writer on success, or advances the
  -- applied index with no write when the lessor rejects the request.
  by_cases hg : grants = true ∧ m.data ≠ [] ∧ ∃ rq : apply.IRRModel,
      apply.irrDecode m.data = some rq ∧ grantPropOk E.lm rq
  · obtain ⟨hen, hd, rq, hdec, hgr⟩ := hg
    obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (apply.leaseGrant_some_of rq hgr.2.1)
    iintro %Φ ⟨Hpkg, Hrtm, #Hsup, Hpre⟩ HΦ
    icases Hpre with ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9,H10,H11,H12,H13,H14,H15,H16,H17,H18,H19,H20,H21,H22,H23,H24,H25,H26⟩
    icases (applyRights_ticket tk s γ E γr m.index (ciEff γ st.k)).1 $$ H26 with ⟨Ht, Htk⟩
    iapply (hgrant hen s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hM hrt0 hbt hd rq g hdec hgr hg)
      $$ [-HΦ Htk] [HΦ Htk]
    · iframe; iframe #
    inext
    iintro ⟨H1,H2,H3,H4,H5,H6,H7,H8,H9⟩
    iapply HΦ
    iframe H1 H2 H3 H4 H5 H6 H7 H8
    iapply (applyRights_ticket tk s γ E γr m.index m.index).2 $$ [$H9 $Htk]
  wp_start as ⟨Hrtm, #Hsup, #Hsrv, #Hewo, #Hreg, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, Hao, #HLv,
    #Hcm, Hka, HRS, %Hmc, #HAm, %HkA', %Hvi, %Hpo, Hv3, Htok⟩
  icases (applyRights_ticket tk s γ E γr m.index (ciEff γ st.k)).1 $$ Htok with ⟨Htok, HTicket⟩
  have HkA : uint.Z v = uint.Z γr.raft.ai0 + A.length ∧
      true = decide (uint.Z γr.kv.c0 < uint.Z m.index) :=
    ⟨HkA'.1, (decide_eq_true HkA'.2).symm⟩
  obtain ⟨Hp, Hok, Htyp, Hrb⟩ := Hpo
  -- (the claim tie's ghost) the apply thread's claim half, beside the rest buckets' rows
  iunfold srvRestM at HRS
  icases HRS with ⟨HRS, Hclh, Htag⟩
  ihave Htag := srvTag_mono E γr A (A ++ [m]) (List.prefix_append _ _) $$ Htag
  ihave #HsrvL := Hsrv
  ihave Hclh : apply.claimHalf E (kvClaim γr.kv A) $$ [Hclh]
  · rw [← srvClaimM_true]; iexact Hclh
  have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
  wp_apply wp_with_defer as %defer defer
  -- (keepfix-d) the entry's pair, for the consistent index's `SetConsistentIndex`
  ihave #HcpM := isServerM_ciPair _ _ _ _ _ _ _ A m (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv HAm
  -- (keepfix (c) step 1) the triple at the mirror, for the hook and the deferred store
  ihave #HcpT : □ Tripc γr.raft.raft.cl m.index m.term rt $$ []
  · imodintro; iunfold ciTripAt at Hsup; iapply Hsup; iexact HcpM
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%Hrd, #Hsci, #Hlp, ⟨%fv, #Hfv⟩, #Hat, #Hgen, -, -, -, #Hsite⟩
  ihave #Hat' := Hat
  iunfold srvAtomicsM at Hat'
  icases Hat' with ⟨#Hainv, -, #Hkvi⟩
  ihave #Hmono := appliedMono_of_invM s E γr $$ Hainv
  ihave #Huon := srvKVInvsM_uberOn _ _ _ $$ Hkvi
  ihave #Hkvi : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkIg, -, #HrIg, #Htie0, #HsI, %Hktie, %HNx, -, #HwTie, %Hgate⟩
  -- (D11 (β′), ledger amendment 2) no admin entry with auth off (lemma (i)), for the admin gate
  imod kv_log_noAdmin_off γr.raft γr.kv (A ++ [m]) $$ HkIg HrIg HAm with %Hoff0
  have Hna0 := fun hau m hm ht hd rq hdec => authOffKind_admin (Hoff0 hau m hm ht hd rq hdec)
  -- (k0) `c0 ≤ ai0` from `kvInv`, for `NormalClusterOps` `k0` transport
  ihave Hkc0U : |={⊤}=> ⌜uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0⌝ $$ []
  · ihave #HkI0 := HkIg
    iunfold kvInv at HkI0
    icases HkI0 with ⟨#HkI0, -⟩
    have HkvM := kvMainN_sub_of (E := ⊤) (fun _ _ => CoPset.mem_full)
    iinv HkI0 with >Hi Hclose
    try exact HkvM
    icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    imodintro; ipureintro; exact Hok.2.2.2.1
  imod Hkc0U with %Hkc0
  -- (2026-12-12, ledger ae1048086e) a normal entry comes after the boot log (`srvMemCover`'s guard)
  ihave %HGb := srvBootPast_normal_inv γr.raft k0 A m Htyp $$ [HrIg HAm]
  · iframe HrIg HAm
  have HwOk := Hktie.1
  have ⟨hNxP, hNxT, hCpP, hCpT⟩ := HwOk
  imod srvApplyKVOn_writer hPers hReach s E γr ρ.wait x sa (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } $$ Hkvi HKV with
    ⟨HKV, #Hcx, -, -, %Hwf⟩
  obtain ⟨_, -, Hlx⟩ := Hwf
  icases srvApplyKVOn_authOn s E ρ.wait x sa (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } $$ HKV with ⟨HKV, %HaOn⟩
  -- the mode-`on` model before the entry: `(sa, x.log, kvLeases γr.kv A)`, the start's chain
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hka, %Hxch0⟩
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %Hxl⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) $$ [Hka]
  · iunfold kvAppliedOn; iframe Hka; ipureintro; exact Hxch0
  -- the model's step (E2 of the auth plan): the entry admitted and determinate, its state after
  -- (lease timing S5 stage B, ledger 2026-12-07) the fold masks a claimed revocation a later claim superseded
  by_cases hrs : revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m
  · by_cases hen : revokes = true
    · have nops := hmasked hen
      masked_on ({ srvApi.srvChan γ ρ.lw with loan := loan }) (srvUberOn_kv_winLoan (γA := γ) (lw := ρ.lw) loan hkit)
    imod kv_applied_step_on E γr A m x sa _ (kvEntryOn_len _ _ sa x _ m Hok Hlx)
      $$ Hkvi Hka HAm with ⟨%Hpe, -⟩
    exfalso
    exact revokeSkipped_nonRevocable (fun h => hen (hlm.1 h)) Hpe.1 hrs
  imod kv_applied_step_on_ns E γr A m x sa _ (kvEntryOn_len _ _ sa x _ m Hok Hlx) hrs
    $$ Hkvi Hka HAm with ⟨%Hpe, Hka⟩
  obtain ⟨Hpe, Hdet, Hxch, Hch0, Hxcr⟩ := Hpe
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkI', -, #HrI', -, -, -, -, %Hrows', -⟩
  -- (auth-lease S3a rev 7) the entry at the environment's lease mode (`srvKVInvs`'s `lm = E.lm`)
  have hlmE : γr.kv.lm = E.lm := Hrows'.1
  have hpreE : γr.raft.pre = [] := Hrows'.2.1
  have Hpe : plainEntryOn E.lm m := by have h := Hpe; rw [hlmE] at h; exact h
  cap_facts
  imod (kvInvOn_keysA γr (A ++ [m])) $$ HkI' HrI' HAm with %HkeysA
  icases kvAppliedLOn_nx _ _ _ _ HkeysA $$ Hka with ⟨Hka, #Hkc⟩
  -- (d6 round (B) B2, layer C) the entry's KV model step, read off the model's state after it: the identity when the
  -- state's log is the one before (the closes' and the skip's identity rows)
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %HkE⟩
  have hKm : kvModel γr.kv (A ++ [m]) = (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 := by
    unfold kvModel; rw [← HkE]
  have hidE : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log →
      kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := fun h => by
    unfold kvModel; rw [← HkE, ← Hxl]; exact h
  have hiA : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1 := by omega
  -- (#90 r47, ledger 2026-12-09 r47) the claim before the entry does not wrap when a lease-primary entry moves it: it
  -- counts the applied log's `LeasePrimary` entries, at most `|A|`, and `m.index = ai0 + |A| + 1` is a `w64`
  have hnwA : uint.Z (kvClaim γr.kv A) + 1 < 2 ^ 64 := by
    have hb : uint.Z m.index < 2 ^ 64 := by word
    have h0 : 0 ≤ uint.Z γr.raft.ai0 := by word
    have hl := kvClaim_le_length γr.kv A (by omega)
    omega
  iunfold srvFieldsAtM at Hfv
  icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
    #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
  ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
  ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
  ihave #Pnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Palm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Phum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
  · iPkgInit
  ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Perrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
  · -- the entry `i = p + 1`, above `ci`
    icases Hv3 with ⟨Happ, %Hv3, %Hcep⟩
    obtain ⟨hi, hlt, hce, hld⟩ := Hv3
    have hi0 : m.index ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
    have hv : uint.Z γr.kv.c0 < uint.Z m.index := of_decide_eq_true HkA.2.symm
    -- (C1's A2) the rights at the entry: kept, or (an `Authenticate`) its token's right minted
    ihave HtokA := srvTokRights_next γr.raft E _ m.index hce $$ Htok
    wp_auto_lc 1
    irename Hlc1 => HspLc
    wp_if_destruct
    · -- no data: processed with no writes
      icases HtokA with ⟨Htok, -⟩
      have hnil : m.data = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
      ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) (sa, x.log, kvLeases γr.kv A) $$ [Hka]
      · irevert Hka; rw [kvEntryOn_nodata γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m hnil]; iintro Hka
        iexact Hka
      ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x sa _ m.index hiA (Hxch.trans (kvChainAt_snoc_noAlarm γr.kv A m (fun _ hd => absurd hnil hd)).symm)
        (by rw [crevOf_snoc_nodata γr.kv A m hnil]; exact Hxcr) $$ Hka
      ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
      · ihave HRS := srvRestM_nodata E γr A m Htyp hnil $$ HRS
        iunfold srvRestM
        rw [srvClaimM_snoc_noop γr A m (Or.inl hnil), srvClaimM_true]
        iframe HRS Hclh Htag
      icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
      · iframe HRS HAm
      imod applied_predepositM s E γr v m.index x.log x.log Hvi (List.prefix_refl _) (srvClaimM γr (A ++ [m]))
        $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
      ihave HRS := HRSw $$ Hcq
      ihave HKV : iprop(∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
          $$ [HKV Hpre Hka HRS]
      · iexists x, apply.ApplyOut.skipped, sa
        iframe HKV Hpre Hka HRS
        isplitr
        · ipureintro; unfold entryStep; rw [ite_eq_left hnil]; exact ⟨rfl, rfl⟩
        iunfold entryDelivered; ileft; ipureintro; left; exact hnil
      wp_apply hN fv.firstCommit
      · iexact Hnot
      iunfold isServerCI at Hsci
      icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
      imod hskip0 γ st m.index γr ρ.lw E k0 A m Hp hi hlt hiA.symm Htyp hnil
        $$ Hinv Hlp HAm Hst with Hst
      (try wp_auto)
      tail_skipG
    · -- data: the applier, in one critical section after the hook, or without writes
      iunfold isServerCI at Hsci
      icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
      have hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
          uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st := ⟨Hp, hi, hlt, hce, hld⟩
      have hdata : m.data ≠ [] := by
        intro h; apply Hif
        have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
        have h2 := Hdlen.2
        have h1' : (sint.Z d.len).toNat = 0 := h1.symm
        have h3 : sint.Z d.len = 0 := by omega
        word
      obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
      have hdec := hdecL.1
      iunfold srvApplyKVOn at HKV
      icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩, Hrdat⟩
      icombine Hw Hw' gives %Hweq
      subst Hweq
      -- (auth-lease S4 item 7b) the entry's window, its target the items of the model log after the entry
      imod (srvApplyKVW_push hPers hReach E _ HEo.2.2.1.2.1 HwOk ua x _
          (kvEntryOn_extends γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m)) $$ [HKV]
        with ⟨%wn, %Hwn, HKV⟩
      · iframe HsI HwTie HKV
        iintro %_ !>
        rw [HNx]; iexact Hkc
      have Hwn2 : E.lg = true → ∀ s0 T0, wn = some (s0, T0) → T0 = srvApi.itemsOfLog
          (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 :=
        fun hlg s0 T0 h => by obtain ⟨s1, hs1⟩ := Hwn.2 hlg; rw [hs1] at h; cases h; rfl
      obtain ⟨HEP, HEf, HEnn⟩ := HE
      ihave %hRow := haccess γ ci γr.raft.raft.cl TM ρ.lw _ $$ Hhook
      -- the floor its proposer recorded with the entry's claim (and the committed log it is in)
      have he : entryWaitOk ρ E m = iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) := by
        unfold entryWaitOk; rw [ite_eq_left Htyp]
      ihave #Hewo' : iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) $$ []
      · rw [← he]; iexact Hewo
      icases Hewo' with ⟨#Hewc, %Lw, #HLw, %HmLw'⟩
      have HmLw := HmLw'.1
      ihave ⟨%γf, %kid0, #Hcl0, -⟩ := Hewc $$ %rq %id0 %(⟨hdata, hdec, hid⟩)
      ihave #Hgen' := Hgen
      iunfold srvGenAt at Hgen'
      icases Hgen' with ⟨%gidg, -, #Hidg⟩
      -- (R2c) by the claim's key: the incarnation's own claim, or another key's (another
      -- member's, or an earlier incarnation's): no waiter here, the empty floor
      ihave Hfl : iprop(|={⊤}=> ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
          (⌜kid0 = ρ.ids.key⌝ -∗ floorAt γf F)) $$ []
      · by_cases hpx : kid0 = ρ.ids.key
        · ihave #Hcl0o : idClaim ρ.ids id0 m.data γf $$ []
          · iunfold idClaim; rw [← hpx]; iexact Hcl0
          imod idClaim_fact ρ.ids gidg (srvFloorFact E) id0 m.data γf ⊤ (by simp)
            $$ Hidg Hcl0o with Hff
          icases Hff with >#Hff
          iunfold srvFloorFact at Hff
          iunfold srvFloorFacts at Hff
          icases Hff with ⟨%F, #HfF, #HcF⟩
          imodintro
          iexists F
          iunfold srvApi.kvLogLb
          iframe HcF
          iintro -
          iexact HfF
        · ihave HcF : iprop(|==> srvApi.kvLogLb E.γs ([] : mvcc.Log)) $$ []
          · iunfold srvApi.kvLogLb; iapply monoListLbOwn_nil
          imod HcF with #HcF
          imodintro
          iexists []
          iframe HcF
          iintro %hpx'
          exact absurd hpx' hpx
      imod Hfl with ⟨%F, #HcF, #HfFo⟩
      ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Papp
      icases Hai with ⟨-, -, #Hev⟩
      ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq, HEv⟩ := srvRestMB_open E γr A $$ HRS
      rcases Hpe Htyp hdata rq hdec with ((hpL | hgr | hgr | hpr | hget) | ⟨hadm, hns⟩) | hcp | hqr
      rotate_left
      · exact absurd ⟨hlm.2 (by rw [hlmE]; exact hgr.1), hdata, rq, hdec, hgr⟩ hg
      · exact absurd ⟨hlm.1 (hlmE.trans hgr.1), hdata, rq, hdec, hgr, hrs⟩ hractive
      · -- (lease timing S5 stage B, ledger 2026-12-07) a lease-primary claim: `apply.Apply` (no admin
        -- permission, no check of the auth layer), nothing written: the model's state kept (`kvEntryOn_primary`);
        -- as the grant's arm
        have hl := hpr
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hl.1]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hl.2.1
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hl.1]; rfl
        have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inr (Or.inr hpr))
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => by unfold apply.adminKindOk at h; rw [hl.1] at h; exact h,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hl.1 (by decide))⟩)
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m =
            (sa, x.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) :=
          kvEntryOn_primary _ _ _ m rq hdec hl
        have HKr : keepsRestE m := keepsRestE_kind Htyp hdata hdec (Or.inl hl.1)
        hook_preGLP (fun _ : apply.Outcome => True) apply.bkRd (fun _ => rfl)
        ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
        · simp only [apply.certPreV, ↓reduceIte]
          iapply kv_certPre_primaryOn E γr.raft γr.kv HNx x.chain rq x.log hl
          have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
          iapply nxPair_withEq E _ _ hl0 $$ HnxE
          irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
          hdata hdec
        ihave Hrv : apply.revokeOwn E rq $$ []
        · rw [apply.revokeOwn_nonRevoke E rq (by rw [hl.1]; decide)]; itrivial
        imod kv_entry_grantFresh_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hgf
        ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPre E γr.kv A m rq Htyp hdata hdec hpG hlmE Hgf
          $$ [$HGI $HEv]
        ihave #Hgpq := srvGrantIf_permPG E rq hpG $$ HGI
        ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (by rw [hl.1]; decide)
        ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
        ihave #HGf := apply.v3Gate true _ $$ HGf
        ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`), the server's (`srvLpFix.lpev`): L1
        -- `kv_claimPfx_on` gives the prefix `Pc` through the claim, `kvInv_grantIds_nodup` its `Nodup`, `kvInv_claimSpendRec`
        -- the spend, `γlt`'s halves the inclusion (the rest buckets' table, which the entry keeps;
        -- `notes/lease-promise-ghost-s5c.md` §2.4); `True` off the revocable mode
        imod kv_claimPfx_on γr.raft γr.kv A m rq hdec hl.1 Htyp hdata hnwA $$ HkI' HrI' HAm with ⟨%Pc, #HPc, %hPc⟩
        imod kvInv_grantIds_nodup γr.raft γr.kv Pc ⊤ (fun _ _ => CoPset.mem_full) $$ HkI' HPc with %hnd
        have hfixL : E.LPEv = srvLPEv γr.kv E.lg := by
          have HEo2 := HEo
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo2
          rw [hfix.lpev, ← Hrd]
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
        · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by rw [hl.1]; decide)]; itrivial
        ihave #HpkS : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
        · iPkgInit
        ihave Hforce : iprop(|={⊤}=> ∀ mid : w64, ⌜rq.leasePrimary = some mid⌝ -∗
            ∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ E.lpForce mid (kvClaim γr.kv A + W64 1) B
            iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ primaryTicket tk s γ E γr m.index)) $$ [HspLc]
        · by_cases hrev : γr.kv.lm = .revocable
          · cases hmem : rq.leasePrimary with
            | none =>
              imodintro; iintro %mid %hm; cases hm
            | some mid =>
              imod (hprimary (hlm.1 hrev) s γ ci TM E ρ γr k0 A m rq mid
                iprop(ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗
                  lendRead ρ.lw false ∗ unbumpWit ρ.lw) hrev Htyp hdata hdec hl.1 hmem hiA hv hnwA)
                $$ [$HpkS $HsrvL $HkI' $HrI' $HAm $HspLc] with Hact
              imodintro; iintro %mid' %hm
              cases hm; iexact Hact
          have hno := HEo.2.2.1.2.2.2.1.2 (by simp only [ReqNames.kv, Hrd]; exact hrev)
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo
          rw [hfix.force, hno]
          imodintro; iintro %mid - %B Htie; iframe Htie; iunfold srvLPForce; itrivial
        imod Hforce with Hforce
        ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ primaryTicket tk s γ E γr m.index) $$ [Hforce]
        · unfold apply.lpEv
          rw [if_pos ⟨hl.1, rfl⟩]
          iintro %member %hmem
          isplitr
          rotate_left
          · iapply Hforce $$ %member %hmem
          rw [hfixL]
          unfold srvLPEv
          by_cases hrev : γr.kv.lm = .revocable
          · rw [if_pos hrev]
            have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hlmE, hrev]; decide)
            obtain ⟨hlast, hcl, htab, heqv⟩ := hPc
            obtain ⟨j, hj⟩ := hcl member hmem
            ihave #Hsp := kvInv_claimSpendRec γr.raft γr.kv (A ++ [m]) Pc _ member j hrev hj hlast.1 heqv $$ HkI' HPc HAm
            iframe Hsp
            isplitr
            · ipureintro; exact hlg
            iexists Pc
            iframe HPc
            ipureintro
            refine ⟨hlast, hnd, ?_⟩
            intro id hid
            rw [srvIds_lg E _ hlg, appliedTableM_true, hpreE, List.nil_append] at hid
            rw [htab, kvLeases_snoc_nonwrite γr.kv A m (Or.inr (Or.inr fun rq' h => by
              rw [hdec] at h; cases h; exact primaryPropOk_nonwrite rq hl))]
            exact hid
          · rw [if_neg hrev]
            itrivial
        wp_apply Apply_specRec_win (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hA fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ primaryTicket tk s γ E γr m.index) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ _ U (kvClaim γr.kv A) (ccOk_false_nc (by rw [hl.1]; decide) (by rw [hl.1]; decide) (by rw [hl.1]; decide) (by rw [hl.1]; decide)) $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
              ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr,
                %Hstep0, HRes, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
          iframe Hcpq
          ipureintro
          exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
            fun _ => apply.cmpAdmit_nonCmp _ _ (by rw [hl.1]; decide),
            apply.dispatchModeOk_nonKV (by rw [hl.1]; rfl) (by rw [hl.1]; decide),
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
            ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
              rw [backendStep_keep rq x.log oc (by rw [hl.1]; rfl) (by rw [hl.1]; decide) hb, hkeepM]), Hwn.1⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hl.1]; decide))
        replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
        have hkeep := applyStep_primary rq hl true x x' out Hstep0.1
        have hc' := hkeep.1
        have hmod : (sa, x'.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) =
            kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hkeepM, hkeep.2]
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (by rw [hl.1]; rfl)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hl.1]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hl.1 (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by rw [hl.1]; decide) $$ [$HLt $HRS]
        ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (plainOrCmpG_lg E rq hpG) HUok
          $$ HEv
        ihave ⟨HGr, HRes, #Hgrq⟩ := grantReqA_of_res E rq true x.log ar out $$ [$HGr $HRes]
        have hTt : appliedTableM γr (A ++ [m]) =
            dispatchTable x.chain rq true (appliedTableM γr A) := by
          rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hl.1]; decide)) HxchP Hch0,
            kvEntryOn_primary _ _ _ m rq hdec hl]
          simp only
          rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
        · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
              srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
          iapply srvRestT_applyG E γr A m rq true x x' out f _ _ Htyp hdata hdec HkA.2 hTt
            (by rw [hl.1]; decide) (fun h => by rw [hl.1] at h; cases h) (fun r => restOut_primary rq true x x' out r hl Hstep0.1)
            Hstep0.1 Hfb
          iframe HGI HRq Hgrq HLt HRS HEv
          ipureintro; exact Hgo
        ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
        · iPkgInit
        ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
        · iapply isPkgInit_access $$ Plea
        ihave HAu := authnArM_of_ne (GF := GF) true E ar rq out (by rw [hl.1]; decide)
        ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        ihave Hout := cPost_true_cases _ _ _ $$ Hout
        icases Hout with (⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩, HTicket⟩ | ⟨-, %Hne⟩)
        rotate_left
        · exact False.elim (Hne.1 hl.1)
        ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            unbumpWit ρ.lw ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝)
            $$ [Hst Happ Hrtm Hbe Hlh Hub]
        · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub; ipureintro; left; rfl
        tail_finishG sa (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m)
      · -- (#89) an alarm request: `apply.Apply` at the link's rest-bucket write (`cc := true`, one close, `cops.close`)
        have hkC : apply.restWrRq rq := Or.inr (Or.inr hget.1)
        apply_alarm (Apply_specRec_winC (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hA)
          (⟨fun _ => hkC, fun _ h => absurd h (by decide)⟩)
          (hook_preC)
          (tail_onC sa (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) (hidE (by rw [hkeepM])))
      rotate_left
      · -- (N3 3a-ii) a compaction in the cluster's compaction mode (`plainEntryOn`'s last disjunct):
        -- `apply.Apply` (the auth layer checks no permission of a compaction), the log and the model's
        -- state kept (`kvEntryOn_cmp`); its admission (`cmpAdmit`) and permit (`cmpPermRq`) from the
        -- entry's claim (`kv_entry_claim_on`), the permit over the cluster's reached revision
        have hk := hcp.1.1
        have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hk]; decide
        have HchA := HchNA rq hdec HnaK
        have hna : apply.needAdminPermission rq = false := hcp.2.2
        have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hk]; rfl
        have hpC : plainOrCmp rq := Or.inr hcp
        have hnl := plainOrCmp_nonLease rq hpC
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonCmp rq h hk,
            not_authQueryOk_of_none (authQueryOf_none_of_eq rq hk (by decide))⟩)
        imod kv_entry_claim_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hcl
        have Hxl' : x.log = kvModel γr.kv A := by unfold kvModel; rw [← Hxl]
        ihave #HA0 := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _) $$ HAm
        imod (kv_revLbZ_of_rlogLb_on γr.raft γr.kv A ((kvModel γr.kv A).length - 1) (by omega))
          $$ HkI' HrI' HA0 with #HlbA
        ihave #Hgpq := srvGrantIf_perm E rq (fun h => absurd h hnl.1) $$ HGI
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m = (sa, x.log, kvLeases γr.kv A) :=
          kvEntryOn_cmp _ _ _ m rq hdec hcp
        have HKr : keepsRestE m := keepsRestE_kind Htyp hdata hdec (Or.inr (Or.inl hk))
        hook_preCmpG
        ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
        · simp only [apply.certPreV, ↓reduceIte]
          iapply kv_certPre_cmpOn E γr.raft γr.kv HNx x.chain rq x.log hcp
          have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
          iapply nxPair_withEq E _ _ hl0 $$ HnxE
          irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
        (try wp_auto)
        ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
        have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
          hdata hdec
        ihave Hrv : apply.revokeOwn E rq $$ []
        · rw [apply.revokeOwn_nonRevoke E rq hnl.2]; itrivial
        ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPreN E A rq hnl.1 $$ HEv
        ihave #Hcpq := cmpPermRq_of_entry E γr Hktie.2 A m rq Hcl Htyp hdata hdec hv $$ [$HlbA $HAm]
        ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
        ihave #HGf := apply.v3Gate true _ $$ HGf
        ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
        -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
        ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
        -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`): none but for a lease-primary claim
        -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
        ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
        · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by rw [hk]; decide)]; itrivial
        ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
        · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by rw [hk]; decide)]; itrivial
        wp_apply Apply_specRec_win (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hA fv.lg e m ua fv.w true E wn
          iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
          Qcmp
          iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
          _ _ U (kvClaim γr.kv A) (ccOk_false_nc (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide) (by rw [hcp.1.1]; decide)) $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
            ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr, %Hstep0, HRes, -, #Hdel⟩
        · simp only [↓reduceIte]
          iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
          iframe Hcpq
          ipureintro; exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk,
            fun _ => cmpAdmit_of_entry γr.kv A m rq x.log Hxl' Htyp hdata hdec Hcl,
            apply.dispatchModeOk_nonKV (by rw [hk]; rfl) (by rw [hk]; decide),
            apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
            ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
              rw [backendStep_keep rq x.log oc hkv' hnl.2 hb, hkeepM]), Hwn.1⟩⟩
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hcp.1.1]; decide))
        replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
        have hkeep := applyStep_cmp rq hcp true x x' out Hstep0.1
        have hc' := hkeep.1
        have hmod : (sa, x'.log, kvLeases γr.kv A) =
            kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hkeepM, hkeep.2]
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (by unfold apply.authKVKind; rw [hk]; rfl)
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (by rw [hcp.1.1]; decide))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hcp.1.1 (by decide)))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
        ihave HFS : srvFS s $$ [HFS]
        · rw [← HEo.1]; iexact HFS
        ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ hnl.2 $$ [$HLt $HRS]
        ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (fun h => absurd h hnl.1) HUok $$ HEv
        ihave HRS := srvRestM_applyP E γr A m rq true x x' out f Htyp hdata hdec HkA.2
          hpC Hstep0.1 Hfb $$ [HLt HRS HEv]
        · iframe HGI HRq HLt HRS HEv
          isplitl []
          · iapply grantReqA_nonGrant E rq true out hnl.1
          ipureintro; exact Hgo
        ihave HAu := authnArM_of_ne true E ar rq out (by rw [hk]; decide)
        ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
        ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
        have hcrStep := crevOf_applyStepOn γr.kv A m rq true x x' out (fun hk => plainEntryOn_cmpOk Hpe Htyp hdata rq hdec hk)
          Htyp hdata hdec (decide_eq_true hv) Hstep0.1 Hxch Hxcr
        tail_onG sa (kvLeases γr.kv A) (hidE (by rw [hkeepM]))
          (skip_metadata γr.kv A m rq hdec (hcrStep.symm.trans (Hne.2.2.1.trans Hxcr)) Hne.1)
      · -- an auth query (#102 item 5)
        have HKr : keepsRestE m := keepsRestE_query Htyp hdata hdec hqr
        query_arm ({ srvApi.srvChan γ ρ.lw with loan := loan }) (fun B => B = d) apply.bkRd d.be
          (fun _ _ _ B => by rw [Hda]; exact .rfl)
          (hook_preG (fun _ : apply.Outcome => True) (fun _ => hidA) apply.bkRd (fun _ => rfl) hoth.2.2.2.2.1 hoth.2.1);
          (query_openG ({ srvApi.srvChan γ ρ.lw with loan := loan })) =>
          (tail_onG sa (kvLeases γr.kv A) hidA
            (skip_metadata γr.kv A m rq hdec (skip_crev_nonCmp γr.kv A m rq hdec hoth.2.1) hoth.2.2.2.2.1))
      · -- (auth-lease S3a2 §4) a request of the auth-on log at the lease mode: plain, or a leased put or
        -- transaction (`plainReqL`); the arms read only `kvCover`'s facts
        obtain ⟨-, hna, hpk⟩ := plainReqL_facts _ rq hpL
        have hcv := kvCover_of_plainReqL _ rq hpL
        have HnaK : apply.dispatchKind rq ≠ .alarm := kvCover_nonAlarm rq hcv
        have HchA := HchNA rq hdec HnaK
        have hnl : apply.dispatchKind rq ≠ .leaseGrant ∧ apply.dispatchKind rq ≠ .leaseRevoke := by
          have h := hcv; unfold kvCover at h
          constructor <;> intro hk <;> rw [hk] at h <;> exact h.elim
        icases HtokA with ⟨Htok, -⟩
        have hrq' : apply.rqOk E.lm x.log rq :=
          hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_notPutget rq h hpk,
            not_authQueryOk_of_none (authQueryOf_none_of_putget rq hpk)⟩)
        ihave #Hgpq := srvGrantIf_perm E rq (fun h => absurd h hnl.1) $$ HGI
        -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
        ihave HFSE : E.FS $$ [HFS]
        · rw [HEo.1]; iexact HFS
        ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
              uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
        · iunfold apply.ciSplit
          iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
          iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
          iframe Hst' Hbe' Hrtm'
          isplitr
          · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
          iintro ⟨Hst', Hbe', Hrtm'⟩
          iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
          ipureintro; exact Hf'
        ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
              m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
        · simp only [↓reduceIte]; iexact HSp
        by_cases hkv : apply.isKVKind (apply.dispatchKind rq) = true
        · -- a KV request: the latest-state triple (`kvSpecL`), the verdict at the row's history
          ihave Hrv : apply.revokeOwn E rq $$ []
          · rw [apply.revokeOwn_nonRevoke E rq (fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv)]
            itrivial
          icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf,
            #Hlend, #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
          ihave ⟨%stl', #Hasf', #HUK⟩ := srvUberOn_kv_winLoan (γA := γ) (lw := ρ.lw) loan hkit s E wn γa ua hM T $$ []
          · iframe Huon Papp Hb
          icombine Hasf Hasf' gives %Hst
          have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
          subst Hst'
          ihave ⟨HL, HLback⟩ := auth.ownFuT_lend stl γa hs $$ [Hfu Htie]
          · iframe Hfu Htie
          -- (the auth-on snapshot plan's Prove step) the checks take the write token too
          ihave HL : auth.latestResC stl (.on γa) T hs $$ [HL HT]
          · iunfold auth.latestResC; iframe HL; simp only [auth.authWHeldM]; iexact HT
          have hpK : plainReqL γr.kv.lm rq := by rw [hlmE]; exact hpL
          have hlmK : E.lg = false → γr.kv.lm = .none := fun hg => by
            rw [hlmE]; exact apply.AEnv.lm_of_lg_false hg
          -- the model's table is the server's live set when leases are granted (an empty raft prefix)
          have hTids : E.lg = true →
              (kvLeases γr.kv A).ids = srvIds E (appliedTableM γr A).ids := fun hg => by
            rw [srvIds_lg E _ hg, appliedTableM_true, hpreE, List.nil_append]
          have hidX : apply.closeOk x.chain rq x.log E.lg (srvIds E (appliedTableM γr A).ids)
              (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) x.log →
              kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := by
            rintro ⟨oc, -, hX, -, hl⟩
            exact hidE ((kv_log_capLT γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK E.authMode γa hM
                E.lg _ hlmK hTids hs Hhl Hdet HxchC oc hX).symm.trans hl)
          have HKr : keepsRestE m := keepsRestE_kind Htyp hdata hdec (Or.inr (Or.inr (Or.inr hkv)))
          hook_preG (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) hidX apply.bkRd (fun _ => rfl) (fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv)
            (fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv)
          ihave #HcpW : apply.certPreVW true E x.chain rq x.log
              (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) $$ []
          · iapply certPreVW_of_log E γr.raft γr.kv HNx x.chain rq x.log _ _ (fun oc hX => kv_log_capLT γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK E.authMode γa hM
                E.lg _ hlmK hTids hs Hhl Hdet HxchC oc hX)
            isplitl []
            · iexact Hkc
            · iexact HnxE
          ihave #HcpW := apply.certPreVW_guard (kvClaim γr.kv A) true E x.chain rq x.log _ $$ HcpW
          ihave HKV := applyKV_kvOwnPre true E wn ua x (srvIds E (appliedTableM γr A).ids)
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ [HKV Hhk Hst Happ Hrtm Hbe HlhB HubB]
          · iframe HKV Hhk Hst Happ Hrtm Hbe HlhB HubB HcpT
            isplitr; · ipureintro; exact hpre
            iunfold apply.revokeTransfer
            iintro %h
            have hnr : apply.dispatchKind rq ≠ .leaseRevoke := fun h => by rw [h] at hkv; simp [apply.isKVKind] at hkv
            exact absurd h.2.1 hnr
          (try wp_auto)
          wp_apply Apply_kvSpecL_win (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hK fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ (.quota .backend) (auth.latestResC stl (.on γa) T) hs _
            (kvClaim γr.kv A) (nsAt γr.kv A) $$ [Hclh Hlro HKV Htt HRD HFSE HSpT HRS HLt Hrv HL] as %ar %id
              ⟨Hclh, Hlro, Htt, Hrt, HRD, HFS, -, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HRS, -, %Hstep0,
                HRes, -, HL, %HXo, %HXe, #HpW, #Hdel⟩
          · simp only [↓reduceIte]
            iframe HUK Hwok' HRD He HKV Htt HcpW HFSE HSpT HRS HLt Hrv HL Hclh Hlro
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe HcF
            isplitr
            · ipureintro; exact ⟨hdecL, hid, apply.rqOk_kv _ _ _ _ hkv hrq', HaOn ▸ hdk⟩
            ipureintro
            refine ⟨⟨fun hlg _ hcf ⟨oc, hX, hne⟩ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc' hb he => by
              have h1 : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log oc' := by
                have := kvOutL_of_pass _ hs _ _ rq x.log oc oc' hX hne (Or.inl hb); rwa [hM] at this
              exact kv_log_free γr.kv A x.chain γr.kv.lm (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hna hkv hpK γa hs Hhl
                Hdet HxchC oc' hcf h1 (Or.inr (by rw [hTids hlg]; exact he))), Hwn.1⟩,
              by rw [HxchC, hAuthOn], apply.authKVKind_of_isKVKind _ hkv,
              fun _ h _ => by rw [h] at hkv; simp [apply.isKVKind] at hkv⟩
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          have hnr : apply.dispatchKind rq ≠ .leaseRevoke := fun h => by
            rw [h] at hkv; simp [apply.isKVKind] at hkv
          irevert HLt HRS
          rw [apply.revokeIdsA_nonRevoke _ _ _ _ hnr, apply.revokeRestA_nonRevoke _ _ _ _ _ hnr]
          iintro HLt HRS
          have HnSk0 : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := apply.not_claimSkips_kind hnr
          have HXo' : ∀ o b, out = .dispatched o b → apply.capOut (nsAt γr.kv A) rq (apply.kvOutL (.on γa) hs
              (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log) o := by
            intro o b h; refine apply.capOut_mono (fun _ hx => ?_) (HXo o b h rfl)
            have := apply.kvOutL_of_Cl HnSk0 hx; rwa [hM] at this
          -- (S3a2) the outcome lease-exact at the model's table unless plain (`E.lg = false`: lease mode `none`)
          have HXL : ∀ o b, out = .dispatched o b → apply.capOut (nsAt γr.kv A) rq (apply.kvOutL (.on γa) hs
              (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log) o ∧
                (plainCover rq ∨ apply.leaseExactL (kvLeases γr.kv A).ids rq x.log o) := by
            intro o b h
            refine ⟨HXo' o b h, ?_⟩
            cases hg : E.lg
            · left
              have hp0 : plainReqL .none rq := by rw [← hlmK hg]; exact hpK
              exact ((plainReqL_none rq).1 hp0).1
            · right; rw [hTids hg]; exact HXe o b h rfl hg
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (fun hk => by unfold kvCover at hcv; rw [hk] at hcv; exact hcv.elim))
          replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2
          obtain ⟨hc', hmod⟩ := kvOn_after_cap γr.kv A γr.kv.lm sa _ x x' m rq out Htyp hdata hdec hv hna hkv hpK
            γa hs Hhl Hdet HxchC Hstep0.1 HXL
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_of_capOut (nsAt γr.kv A) γa hs sa Hhl rq x.log _ out HXo' (fun o b h => (HXL o b h).2)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_of_why E.authMode γa hM hs sa Hhl ar rq x.log out (fun b h => by
              have h' := HXo' _ b h
              unfold apply.capOut at h'
              split at h'
              · cases h'
              · exact h')) $$ HpW
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_putget rq hpk))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          iunfold auth.latestResC at HL
          icases HL with ⟨HL, HT⟩
          simp only [auth.authWHeldM]
          ihave ⟨Hfu, Htie'⟩ := HLback $$ HL
          ihave HAR := Hcl $$ %hs %sa Hfu Htie' %Hhl HT Htp
          ihave HFS : srvFS s $$ [HFS]
          · rw [← HEo.1]; iexact HFS
          ihave HEv := srvEver_snoc E A m $$ HEv
          ihave HRS := srvRestM_applyP0 E γr A m rq true x x' out f Htyp hdata hdec HkA.2
            (Or.inr hcv) Hstep0.1 Hfb $$ [HLt HRS HEv]
          · iframe HGI HRq HLt HRS HEv
          ihave HAu : authnArM true E ar rq out $$ []
          · iapply (authnArM_of_ne true E ar rq out (by intro h; rw [h] at hpk; simp [putgetKind] at hpk))
          ihave HGA0 := grantArM_not_grantW E ar rq out hnl.1
          ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out hnl.2 HnaK
          tail_onG sa (kvLeases γr.kv A) (hidE (by rw [← hmod]; exact Hne.1))
            (skip_metadata γr.kv A m rq hdec (skip_crev_nonCmp γr.kv A m rq hdec
              (fun he => by rw [he] at hkv; cases hkv)) (fun he => by rw [he] at hkv; cases hkv))
        · -- a cluster request: `apply.Apply` at the link's cluster save (`cc := true`, `bkToksC`: the hook's run and the
          -- link's one close, `cops.close`), the log kept
          have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by simpa using hkv
          have hp : plainCover rq := by
            rcases plainReqL_cases _ rq hpL with h | h
            · exact h.1
            · exfalso; rcases h with h | h <;> rw [h] at hkv' <;> simp [apply.isKVKind] at hkv'
          obtain ⟨hw, hfl⟩ := putget_nonKV _ hpk hkv'
          have hkeepM := kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna hw
          have hkC : apply.restWrRq rq := by
            have hk2 := hpk; unfold putgetKind at hk2
            unfold apply.restWrRq
            rcases hk2 with h | h | h | h | h <;> rw [h] at hkv' ⊢ <;> simp [apply.isKVKind] at hkv' ⊢
          hook_preC
          ihave #Hcp : apply.certPreV true E x.chain rq x.log $$ []
          · simp only [apply.certPreV, ↓reduceIte]
            iapply kv_certPre_keep E γr.raft γr.kv HNx x.chain rq x.log hp hw
            have hl0 : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log := by rw [hkeepM]
            iapply nxPair_withEq E _ _ hl0 $$ HnxE
            irevert Hkc; rw [hl0]; iintro #Hkc; iexact Hkc
          (try wp_auto)
          ihave %Hat := entryWaitOk_attr ρ E m Htyp $$ Hewo
          have Hrr := restReqOk_of_attr γr.raft γr.kv.c0 A m rq Hmc HGb (by rw [← Hrd]; exact Hat) Htyp
            hdata hdec
          ihave Hrv : apply.revokeOwn E rq $$ []
          · rw [apply.revokeOwn_nonRevoke E rq (by first | exact plainOrCmpG_rev _ rq (Hpl rq hdata hdec) | exact plainOrCmpG_rev .none rq (Or.inl (Or.inl hp)))]; itrivial
          ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPreN E A rq (plainOrCmp_nonLease rq (Or.inl hp)).1 $$ HEv
          ihave #Hcpq := apply.cmpPermRq_nonCmp E rq (plainCover_nonCmp rq hp)
          ihave #Hcpq := apply.v3Gate true _ $$ Hcpq
          ihave #HGf := apply.v3Gate true _ $$ HGf
          ihave #Hgpq := apply.v3Gate true _ $$ Hgpq
          -- (fix8) a lease-primary request's second write-back token, from the entry's unused admin tokens
          ihave Hlw := apply.lpWT_of_adminWTs E rq (kvClaim γr.kv A) true (fun _ => hnwA) $$ Hawt
          -- (S5c, ledger 2026-12-10 pg19) the claim's evidence (`lpEv`): none but for a lease-primary claim
          -- (#90 S8c, 5e text 3) the grant's evidence (`grantEv`): none but for a grant
          ihave Hge : apply.grantEv E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true $$ []
          · rw [apply.grantEv_nonGrant _ _ _ _ _ _ (by intro h; rw [h] at hpk; simp [putgetKind] at hpk)]; itrivial
          ihave Hle : apply.lpEv E rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) true
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) $$ []
          · rw [apply.lpEv_nonPrimary _ _ _ _ _ (by intro h; rw [h] at hpk; simp [putgetKind] at hpk)]; itrivial
          wp_apply Apply_specRec_winC (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hA fv.lg e m ua fv.w true E wn
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
              ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
            _ _ U (kvClaim γr.kv A) ⟨fun _ => hkC, fun _ h => absurd h (by decide)⟩ $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HSpT HRS HLt Hhk HEv Hrv Hlw Hle Hge] as %ar %id
              ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr, %Hstep0, HRes, -, #Hdel⟩
          · simp only [↓reduceIte]
            iframe Happl Hwok' HRD He HKV Htt Hcp HFSE HSpT HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hlw Hle Hge
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe Hst Happ Hrtm Hbe HlhB HubB HcF HcpT
            iframe Hcpq
            ipureintro; exact ⟨hpre, ⟨hdecL, hid, hrq', HaOn ▸ hdk, fun _ => apply.cmpAdmit_nonCmp _ _ (plainCover_nonCmp rq hp),
              apply.dispatchModeOk_nonKV hkv' (plainOrCmp_nonLease rq (Or.inl hp)).2, apply.restReqOk_leases _ _ _ _ _ Hrr, apply.restAlarmOk_other _ _ _ HnaK⟩,
              ⟨fun hlg _ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc hb _ => by
                rw [backendStep_keep rq x.log oc hkv' (plainOrCmp_nonLease rq (Or.inl hp)).2 hb, hkeepM]), Hwn.1⟩⟩
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (fun hk => hw (by rw [hk]; simp [writeKind])))
          replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2.2
          have hkeep := applyStep_keep rq true x x' out hp hw Hstep0.1
          have hc' := hkeep.2
          have hmod : (sa, x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
            rw [hkeepM, hkeep.1]
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_nonAuthKV sa x.log _ rq out (by
              unfold apply.authKVKind; rw [hkv']
              have hk := hpk; unfold putgetKind at hk
              rcases hk with hk | hk | hk | hk | hk <;> rw [hk] <;> rfl)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_nonPut ar rq sa out (fun h => by rw [h] at hkv'; simp [apply.isKVKind] at hkv'))
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_putget rq hpk))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          ihave HFS : srvFS s $$ [HFS]
          · rw [← HEo.1]; iexact HFS
          ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by first | exact plainOrCmpG_rev _ rq (Hpl rq hdata hdec) | exact plainOrCmpG_rev .none rq (Or.inl (Or.inl hp))) $$ [$HLt $HRS]
          ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (fun hk => absurd hk (plainOrCmp_nonLease rq (Or.inl hp)).1) HUok $$ HEv
          ihave HRS := srvRestM_applyP E γr A m rq true x x' out f Htyp hdata hdec HkA.2
            (Or.inl hp) Hstep0.1 Hfb $$ [HLt HRS HEv]
          · iframe HGI HRq HLt HRS HEv
            isplitl []
            · iapply grantReqA_nonGrant E rq true out (plainOrCmp_nonLease rq (Or.inl hp)).1
            ipureintro; exact Hgo
          ihave HAu : authnArM true E ar rq out $$ []
          · iapply (authnArM_of_ne true E ar rq out (by intro h; rw [h] at hpk; simp [putgetKind] at hpk))
          ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
          ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
          tail_onC sa (kvLeases γr.kv A) (hidE (by rw [hkeepM]))
      · -- an admin request: the auth row's admin steps (`adminEntryOn`)
        have HnaK : apply.dispatchKind rq ≠ .alarm := adminKindOk_nonAlarm rq hadm
        have HchA := HchNA rq hdec HnaK
        by_cases hka : apply.dispatchKind rq = .authenticate
        · -- (C1's A2) an `Authenticate`: the right to its token minted at the consistent index
          -- the backend reads, `ciEff γ st.k` (`srvTokRights_next`); its response (A3) dropped
          have hna : apply.needAdminPermission rq = false := by
            have h := hadm; unfold apply.adminKindOk at h; rw [hka] at h; exact h.1
          obtain ⟨am, ham⟩ := Option.isSome_iff_exists.mp (apply.dispatchKind_authenticate rq hka)
          -- the right to the token `<prefix>.<ci>` at the consistent index the backend reads
          icases HtokA with ⟨-, Hmint⟩
          ihave Hm := Hmint $$ %γa %am.simpleToken %am.name []
          · ipureintro; exact hM
          imod Hm $$ [] with ⟨Htok, Hfr⟩
          · iunfold tokOrigin
            iexists A, m, rq, am, ciEff γ st.k
            isplitr
            · iexact HAm
            ipureintro; exact ⟨Htyp, hdata, hdec, ham, Hcep.1, Hcep.2, rfl, rfl⟩
          ihave #HSpA : apply.ciSplitAt E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
                uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
              (ciEff γ st.k) $$ []
          · iunfold apply.ciSplitAt
            iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
            iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt)
            iframe Hst' Hbe' Hrtm'
            isplitr
            · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
            iintro ⟨Hst', Hbe', Hrtm'⟩
            iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
            ipureintro; exact Hf'
          obtain ⟨hkv', hfl⟩ := adminKindOk_kinds rq hadm
          have hidA : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := hidE (by
            rw [kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna
              (by rw [hka]; simp [writeKind])] <;> rfl)
          -- (D67 lead 5) `Authenticate`'s chain takes any lent read
          have HKr : keepsRestE m := keepsRestE_kind Htyp hdata hdec (Or.inr (Or.inr (Or.inl hka)))
          hook_preG (fun _ : apply.Outcome => True) (fun _ => hidA) apply.bkRd (fun _ => rfl) (adminKindOk_nonLP rq hadm)
            (by rw [hka]; decide)
          icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc, #Hasf, #Hlend,
            #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
          ihave Hx := apply.adminExtra_authenticate E γa rq hs _ am (ciEff γ st.k) hka ham Hcep.2 $$ [HSpA Hfr]
          · iframe HSpA Hfr
          ihave #HUA := srvUberOn_adm_winLoan (γA := γ) (lw := ρ.lw) loan hkit s E wn γa ua stl bel T Pk Wb hM HPk (G := E.adminGate) $$ []
          · iframe Huon Papp Hb Hasf Hwbc
            iexact Hsteps
          (try wp_auto)
          wp_apply adminEntryOn_win (Ch := { srvApi.srvChan γ ρ.lw with loan := loan }) hAd E.adminGate fv.lg e m ua fv.w true E wn
              iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
                ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                  uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
              iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
                ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
              iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
                applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
              (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot γa stl
              bel T Pk Wb sa _ hs (srvIds E (appliedTableM γr A).ids) apply.bkRd _ hM hns HPk $$ [Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD Hfu Htie HT Htp HRS Hlc Hawt Hhk Hx]
              as %ar %id ⟨HRD, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, %Hstep0, HRes, #Hdel, -,
                HRS, HT, Htp, %hs', %sa', Hfu, Htie, %Hsa', Hout, #HtA0, HAu0⟩
          · simp only [↓reduceIte]
            iframe HUA Hwok' HRD He HKV Htt HT Htp Hlend HRS Hlc Hawt Hhk
            isplitr
            · iunfold entryRegd at Hreg
              ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
              iexact Hr1
            isplitr
            · iexact Hlgnn
            iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
            isplitr
            · ipureintro; exact hpre
            isplitr
            · ipureintro; exact ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, (fun h => absurd (hna.symm.trans h) (by decide)), fun h => absurd (hna.symm.trans h) (by decide)⟩
            isplitr
            · ipureintro; exact Hchd
            isplitl [Hfu Htie]
            · iframe Hfu Htie; ipureintro; exact Hhl
            iunfold apply.adminExtraG; iintro -; iexact Hx
          ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
          obtain ⟨Hstep, hl', hc'⟩ := Hstep0
          have Hstep0 : apply.applyStep rq true x x' out ∧ apply.applyFloorOk rq true F x.log out :=
            ⟨Hstep, applyFloorOk_nonFloor rq true F x.log out hfl⟩
          have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true :=
            apply.not_claimSkips_kind (adminKindOk_nonRevoke rq hadm)
          have hR : adminStateR rq sa sa' := by simpa using Hsa'.2
          have hsa : sa' = sa := by
            unfold adminStateR at hR; rw [hka] at hR; split at hR <;> exact hR
          subst sa'
          have hw : ¬ writeKind (apply.dispatchKind rq) := by rw [hka]; simp [writeKind]
          have hmod : (sa, x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
            rw [hl', kvEntryOn_keep γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hna hw]
          have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
            authTie_nonAuthKV sa x.log _ rq out (adminKindOk_nonAuthKV rq hadm)
          ihave #HpR : putRejTie ar rq sa out $$ []
          · iapply (putRejTie_nonPut ar rq sa out (by rw [hka]; decide))
          ihave #HqA : apply.authQueryAr ar rq sa out $$ []
          · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hka (by decide)))
          ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
          · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
          ihave HAR := Hcl $$ %hs' %sa Hfu Htie %Hsa'.1 HT Htp
          ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HRS HLt HEv]
          · iapply srvRestM_admin E γr A m rq Htyp hdata hdec hadm; iapply srvRestMB_close; iframe HLt HGI HRq HEv; iexists f; iframe HRS; ipureintro; exact Hfb
          -- (C1's A3) the response, for the waiter
          ihave HAu : authnArM true E ar rq out $$ [HAu0]
          · iapply (authnArM_of_on E γa ar rq out hM) $$ HAu0
          ihave HGA0 := grantArM_not_grantW E ar rq out (adminKindOk_nonGrant rq hadm)
          ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out (adminKindOk_nonRevoke rq hadm) HnaK
          ihave Hclh : apply.claimHalf E (apply.claimNext (kvClaim γr.kv A) rq true) $$ [Hclh]
          · rw [apply.claimNext_other (adminKindOk_nonPrimary rq hadm)]; iexact Hclh
          tail_onG sa (kvLeases γr.kv A) hidA
            (skip_metadata γr.kv A m rq hdec (skip_crev_nonCmp γr.kv A m rq hdec
              (by rw [hka]; decide)) (adminKindOk_nonPrimary rq hadm))
        icases HtokA with ⟨Htok, -⟩
        have hna := adminKindOk_needAdmin rq hadm hka
        obtain ⟨hkv', hfl⟩ := adminKindOk_kinds rq hadm
        have hidA : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := hidE (by
          rw [kvEntryOn_admin γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv
            (adminDispatchKind_of_adminKindOk rq hadm hna)] <;> rfl)
        have ha := adminDispatchKind_of_adminKindOk rq hadm hna
        have hau : γr.kv.au = true := by
          cases h : γr.kv.au
          · have he := Hna0 h m (List.mem_append_right A (List.mem_singleton_self m)) Htyp hdata rq hdec
            rw [ha] at he
            cases he
          · rfl
        have aops := adminOps hau
        icases srvAuthApplyResB_installed s E γa sa hM $$ HAR with
          ⟨%stl, %da, %T, %hs, %Hda, #Hasf, #Hlend, #Hins, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
        -- (H5) the cap raised to the log with `m`, and the step's cap permission
        have hsaA : kvAuth γr.kv A = sa := by
          unfold kvAuth; rw [← Hxl]
        have hdetA : authDet rq sa := Hdet Htyp hdata rq hdec hv hna
        iunfold auth.authOwnFu at Hfu
        icases Hfu with ⟨Hown, Hfuel⟩
        imod authHistTie_raise E γr γa A m rq hs sa
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            ⊤ hM Htyp hdata hdec hv hna hka hsaA hdetA Hhl (by simp) (by simp) $$ [Hown]
          with ⟨Hown, Hx⟩
        · try simp only [srvAuthSt0] at *
          iframe Htie0 HAm Hown
        ihave Hfu : auth.authOwnFu γa hs $$ [Hown Hfuel]
        · iunfold auth.authOwnFu; iframe Hown Hfuel
        icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
        -- (the claim tie's ghost) the lease-primary applier's resource, lent (`srvLrOwn_lend`)
        ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
        ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
        · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
        have hda := srvBkTie_inj da dB (Hda.symm.trans Hd)
        subst da
        ihave Hwt := srvWT_at E dB Hd $$ Hwt
        ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
        · iunfold apply.applyTok; iexact Hmr
        ihave #HhookE : HkSp γ ci γr.raft.raft.cl TM ρ.lw #E.f $$ []
        · rw [← HEf]; iexact Hhook
        imod aops.prepare γ TM γr ρ.lw E k0 A m st ci b rt hiA rq Htyp hdata hdec hadm ha hv
          (TMsc γr.raft.raft.cl) (TMsch γr.raft.raft.cl) s dB Hd HEnn (congrFun HEP dB)
          (fun _ => hbt dB Hd) _ wn rfl { srvApi.srvChan γ ρ.lw with loan := loan } x ua γa hM stl T hs
          (by rw [hsaA]; exact Hhl) hna (by rw [hsaA]; exact hdetA)
          $$ [Hst Happ Hrtm Hbe HlhB HubB Hwt Hrt HKV] with ⟨#HnxT, #HUA, HKV⟩
        · iframe Hinv Hlp HrIg HAm HbhB HhookE Papp Hb Hasf Hins Hwt Hrt HKV
          iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
          ipureintro; exact hpre
        ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
        · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
        (try wp_auto)
        wp_apply adminEntryCall_win (apply_admin_entry_call (apply.Apply.wp_callL hA0)) True
            fv.lg e m ua fv.w true E wn { srvApi.srvChan γ ρ.lw with loan := loan }
            iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
              ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
                uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
            □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
            iprop(applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
              applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) x rq id0 RD
            (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot γa stl
            dB.be T (E.Pk dB) (apply.bkWT dB) sa _ hs hM hns $$ [HKV Htt HRD Hfu Htie HT Htp HRS Hlc Hawt Hx]
            as %ar %id ⟨HRD, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, %Hstep0, HRes, #Hdel, -,
              HRS, HT, Htp, %hs', %sa', Hfu, Htie, %Hsa', Hout, #HtA0, -⟩
        · simp only [↓reduceIte]
          iframe HUA Hwok' HRD He HKV Htt HT Htp Hlend HRS Hlc Hawt
          isplitr
          · iunfold entryRegd at Hreg
            ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
            iexact Hr1
          isplitr
          · iexact Hlgnn
          isplitr
          · ipureintro; exact ⟨hdecL, hid, hadm, HaOn ▸ hdk, Hrb, fun _ => trivial⟩
          isplitr
          · ipureintro; exact Hchd
          isplitl [Hfu Htie]
          · iframe Hfu Htie; ipureintro; exact Hhl
          iexact Hx
        ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
        obtain ⟨Hstep, hl', hc'⟩ := Hstep0
        have Hstep0 : apply.applyStep rq true x x' out ∧ apply.applyFloorOk rq true F x.log out :=
          ⟨Hstep, applyFloorOk_nonFloor rq true F x.log out hfl⟩
        have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true :=
          apply.not_claimSkips_kind (adminKindOk_nonRevoke rq hadm)
        have hR : adminStateR rq sa sa' := by simpa using Hsa'.2
        have hmod : (sa', x'.log, kvLeases γr.kv A) = kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
          rw [hl']
          exact outcomeOn_eq γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) (sa', x.log, kvLeases γr.kv A) m Hdet
            (outcomeOn_of_adminStateR γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq sa' Htyp hdata hdec hv (adminDispatchKind_of_adminKindOk rq hadm hna) hR)
        have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
          authTie_nonAuthKV sa x.log _ rq out (adminKindOk_nonAuthKV rq hadm)
        -- (E3x) the result's tie at the model's step
        have hsa : sa' = adminNext rq sa :=
          (Prod.mk.inj (hmod.trans (kvEntryOn_admin γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata
            hdec hv (adminDispatchKind_of_adminKindOk rq hadm hna)))).1
        ihave #HpR : putRejTie ar rq sa out $$ []
        · iapply (putRejTie_nonPut ar rq sa out (fun h => by have hn := adminKindOk_nonAuthKV rq hadm; rw [h] at hn; exact absurd hn (by decide)))
        ihave #HqA : apply.authQueryAr ar rq sa out $$ []
        · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_admin rq hadm))
        ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
        · rw [← hsa]; iexact HtA0
        ihave HAR := Hcl $$ %hs' %sa' Hfu Htie %Hsa'.1 HT Htp
        ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HRS HLt HEv]
        · iapply srvRestM_admin E γr A m rq Htyp hdata hdec hadm; iapply srvRestMB_close; iframe HLt HGI HRq HEv; iexists f; iframe HRS; ipureintro; exact Hfb
        ihave HAu : authnArM true E ar rq out $$ []
        · iapply (authnArM_of_ne true E ar rq out hka)
        ihave HGA0 := grantArM_not_grantW E ar rq out (adminKindOk_nonGrant rq hadm)
        ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out (adminKindOk_nonRevoke rq hadm) HnaK
        ihave Hclh : apply.claimHalf E (apply.claimNext (kvClaim γr.kv A) rq true) $$ [Hclh]
        · rw [apply.claimNext_other (adminKindOk_nonPrimary rq hadm)]; iexact Hclh
        ihave Hj := aops.finish γ γr ρ.lw E k0 A m st ci b rt hiA rq Htyp hdata hdec hadm ha hv sa sa' hsaA hsa
          $$ [$Hinv $Hlp $HAm $Hout]
        tail_finishG sa' (kvLeases γr.kv A)

/-- **`applyEntryNormal.spec`**, in the environment's auth mode (step 6 of the auth-mode merge,
2026-10-30): with auth on `wp_proofOn`'s, case by case on `v3`; an off mode excluded by the server's
view (`isServerM_off`; no-mode N3 m5a, 2026-12-06: until then `wp_proofOff`'s). -/
theorem EtcdServer.applyEntryNormal.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hN : notify.Notifier.Notify.spec (GF := GF) (hG := hG))
    (hL : EtcdServer.isLeader.spec (GF := GF) (hG := hG))
    (hE : config.ServerConfig.ElectionTimeout.spec (GF := GF) (hG := hG))
    (hA0 : apply.Apply.spec (GF := GF) (hG := hG))
    (hUb : apply.uberApplier.Apply.spec (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZI : zap.Int64.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (hQ : queryEntryOn.spec (GF := GF) (hG := hG)) (qo : Option Qp := none)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    -- (2026-12-14, #92 7705547907) the data family's claim-write law, for the lease-primary close (`lpCl_link`)
    (hTMc : ∀ cl, tmClaimLaw (GF := GF) (TMsc cl) := by exact fun cl => metaTMR_claimLaw cl) :
    EtcdServer.applyEntryNormal.spec (GF := GF) (hG := hG) qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) := by
  have hOn := EtcdServer.applyEntryNormal.wp_proofOn hGI hGT hC hS hN hL hE hA0 hUb hIs hAG hLg hZS hZI hZE hHB hW hGA hMID hPers hReach hQ qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch) (hCIK := hCIK) (hTMc := hTMc)
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A sa A₀ r rt hany hrt0 hbt
  cases hm : E.authMode with
  | any => exact absurd hm hany
  | offN γo =>
    -- (no-mode N3 m5a) every server runs its store (`isServerM`'s `E.authMode.isOn`)
    have hio : E.authMode.isOn = false := by rw [hm]; rfl
    cases v3 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (iintro %Φ ⟨-, -, -, -, -, #Hsrv, -⟩ -
       iapply (isServerM_off s γ ci TM E ρ γr _ hio (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl)) $$ Hsrv)
  | on γa =>
    have hon : E.authOn = true := by rw [apply.AEnv.authOn_eq, hm]; rfl
    have hOn := hOn s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hm hrt0 hbt
    rw [hon]
    cases v3
    · simp only [srvApplyKVM_true, entryOkM_true, Bool.false_eq_true, ↓reduceIte] at hOn ⊢
      iintro %Φ ⟨#Hpkg, Hrtm, #Hsup, ⟨Hr, Hawt⟩, %Hrb, #Hsrv, #Hew, He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, Hfs, #Hcm, HRS,
        #HA0, %HmA, %Hpo⟩ HΦ
      iapply hOn $$ [Hrtm He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt HRS] HΦ
      iframe Hpkg Hrtm Hsup Hsrv Hew He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hcm HRS HA0
      ipureintro
      exact ⟨HmA, Hpo.1, Hpo.2.1, Hpo.2.2.1, Hpo.2.2.2.1, Hrb trivial,
        Hpo.2.2.2.2.1 trivial, Hpo.2.2.2.2.2⟩
    · simp only [srvApplyKVM_true, kvAppliedM_true, entryOkM_true,
        ↓reduceIte] at hOn ⊢
      iintro %Φ ⟨#Hpkg, Hrtm, #Hsup, ⟨Hr, Hawt⟩, %Hrb, #Hsrv, #Hew, Hrg, He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, Hfs, Hao,
        Hlog, #Hcm, Hka, HRS, %Hmc, #Hrl, %Hv, %Hidx, %Hpre, Hv3, Htok⟩ HΦ
      iapply hOn $$ [Hrtm Hrg He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hao Hlog Hka HRS Hv3 Htok] HΦ
      iframe Hpkg Hrtm Hsup Hsrv Hew Hrg He Hst Hbe Hlr Hgr Hmr HKV Hwt Hfs Hr Hawt Hao Hlog Hcm Hka HRS Hrl Hv3 Htok
      ipureintro; exact ⟨Hmc, Hv, Hidx, Hpre.1, Hpre.2.1, Hpre.2.2, Hrb trivial⟩

end proof

end EtcdGrove
end Perennial
