/-
**The arms of `applyEntryNormal` at the chain the log's alarm set selects** (#89 piece E, 2026-12-24): the apply
thread's chain is the start's, or the capped one over it while the applied log has a `NOSPACE` alarm
(`apply/uber_applier.go:74-84`). For an entry's request, whatever the cap: the outcome under the capped verdict
(`apply.capOut`) is the model's step (`kv_after_cap`, `revoke_after_cap`), so the certificates, the close and the window
hold at that chain; an error can be `ErrNoSpace` only while the alarm is raised (`..._capN`); and an alarm request leaves
the chain of the set after it (`chainAfter_alarmEntry`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyStepCap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVCapOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVChainAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.UberLemmas
public import Spec.errors.Is
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyCmpArmOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmTieLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AlarmNow

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.storage

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]

/-- **A `NOSPACE` alarm is raised in the log `A`.** -/
abbrev nsAt (γk : KVNames) (A : List EntryModel) : Bool := alarmHas (kvAlarms γk.c0 A) alarmTyNoSpace

theorem not_cappedAt_of_free {γk : KVNames} {rq : apply.IRRModel} {A : List EntryModel}
    (h : apply.capFree (nsAt γk A) rq) : ¬ cappedAt γk rq A := fun hc => by
  have := h hc.1; rw [hc.2] at this; cases this

theorem cappedAt_of_not_free {γk : KVNames} {rq : apply.IRRModel} {A : List EntryModel}
    (h : ¬ apply.capFree (nsAt γk A) rq) : cappedAt γk rq A :=
  Classical.byContradiction fun hc => h (capFree_of_not_cappedAt hc)

/-- A request of a kind the capped layer does not refuse is let through. -/
theorem capFree_of_kind (cap : Bool) (rq : apply.IRRModel) (h : apply.cappedRefuses rq = false) : apply.capFree cap rq :=
  fun _ => h

theorem cappedRefuses_of_kind {rq : apply.IRRModel} (h : ¬ writeKind (apply.dispatchKind rq)) :
    apply.cappedRefuses rq = false := by
  cases hr : apply.cappedRefuses rq
  · rfl
  · exact absurd (apply.writeKind_of_cappedRefuses hr) h

/-- **A write applied while the log has a `NOSPACE` alarm is refused** (`apply/capped.go`): an entry whose request the capped
applier refuses (a put, a grant, a transaction with a put: `apply.cappedRefuses`), at an index where the alarm set of the log
before it has `NOSPACE`, leaves the KV state as it was. Its proposer learns `ErrNoSpace` by `noSpaceTie`. What a workload uses
to order its writes against the alarm's rise and its first disarm. -/
theorem kvModelSt_snoc_refused (γk : KVNames) (L : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (hns : alarmHas (kvAlarms γk.c0 L) alarmTyNoSpace = true) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hv : uint.Z γk.c0 < uint.Z m.index) (hdec : apply.irrDecode m.data = some rq)
    (hr : apply.cappedRefuses rq = true) :
    kvModelSt γk (L ++ [m]) = kvModelSt γk L := by
  have hc : capEntry γk.c0 (kvAlarms γk.c0 L) m = { m with data := [] } := by
    unfold capEntry
    exact if_pos ⟨hns, ht, hd, hv, rq, hdec, hr⟩
  unfold kvModelSt
  rw [kvModel_snoc_capped γk L m hc, kvLeases_snoc_capped γk L m hc]

/-- The capped applier refuses every put. -/
theorem cappedRefuses_put {rq : apply.IRRModel} (h : apply.dispatchKind rq = .put) : apply.cappedRefuses rq = true := by
  unfold apply.cappedRefuses; rw [h]; rfl

/-- **A plain KV entry's outcome under the cap is the model's step.** -/
theorem kv_after_cap (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (lm : lease.Mode) (s : OnState)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (hna : apply.needAdminPermission rq = false) (hk : apply.isKVKind (apply.dispatchKind rq) = true)
    (hp : plainReqL lm rq) (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (hdet : entryDetOn γk.c0 s m) (hch : ch = apply.alarmChain true (nsAt γk A) false) (oc : apply.Outcome)
    (hX : apply.capOut (nsAt γk A) rq
      (apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq s.2.1) oc)
    (hex : apply.capFree (nsAt γk A) rq → plainCover rq ∨ apply.leaseExactL s.2.2.ids rq s.2.1 oc) :
    (s.1, oc.logAfter s.2.1, s.2.2) = kvEntryOn γk.c0 ch s m := by
  by_cases hf : apply.capFree (nsAt γk A) rq
  · rw [apply.capOut_of_free _ hf] at hX
    rw [kvEntryOn_free γk A ch s m rq hdec (not_cappedAt_of_free hf) hch]
    exact outcomeOn_eq _ _ _ _ m hdet (outcomeOn_of_kvOutLL lm γk.c0 s m rq ht hd hdec hv hna hk hp γa hs hl oc hX (hex hf))
  · have hc := cappedAt_of_not_free hf
    rw [kvEntryOn_cap_refused γk A ch s m rq ht hd hv hdec hc hch]
    have ho : oc = .rejected .noSpace := by
      unfold apply.capOut at hX; rwa [if_pos ⟨hc.1, hc.2⟩] at hX
    subst ho; rfl

/-- **The log after a plain KV entry's outcome is the model's**, from the apply layer's verdict (`kvOutLT`) under the
cap: with leases tracked, exact at the server's table. -/
theorem kv_log_capLT (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (lm : lease.Mode) (s : OnState)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (hna : apply.needAdminPermission rq = false) (hk : apply.isKVKind (apply.dispatchKind rq) = true)
    (hp : plainReqL lm rq) (M : auth.AuthMode) (γa : auth.AuthNames) (hM : M = .on γa) (lg : Bool) (T : List w64)
    (hlm : lg = false → lm = .none) (hT : lg = true → s.2.2.ids = T)
    (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (hdet : entryDetOn γk.c0 s m) (hch : ch = apply.alarmChain true (nsAt γk A) false) (oc : apply.Outcome)
    (hX : apply.capOut (nsAt γk A) rq
      (apply.kvOutLT M lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq s.2.1 T) oc) :
    oc.logAfter s.2.1 = (kvEntryOn γk.c0 ch s m).2.1 := by
  subst hM
  refine congrArg (fun s : OnState => s.2.1) (kv_after_cap γk A ch lm s m rq ht hd hdec hv hna hk hp γa hs hl hdet hch oc
    (apply.capOut_mono (fun _ h => h.1) hX) (fun hf => ?_))
  rw [apply.capOut_of_free _ hf] at hX
  cases hg : lg
  · left
    have hp0 : plainReqL .none rq := by rw [← hlm hg]; exact hp
    exact ((plainReqL_none rq).1 hp0).1
  · right; rw [hT hg]; exact hX.2 hg

/-- The same where the request is let through, from the auth layer's verdict (`kvOutL`). -/
theorem kv_log_free (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (lm : lease.Mode) (s : OnState)
    (m : EntryModel) (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γk.c0 < uint.Z m.index)
    (hna : apply.needAdminPermission rq = false) (hk : apply.isKVKind (apply.dispatchKind rq) = true)
    (hp : plainReqL lm rq) (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (hdet : entryDetOn γk.c0 s m) (hch : ch = apply.alarmChain true (nsAt γk A) false) (oc : apply.Outcome)
    (hf : apply.capFree (nsAt γk A) rq)
    (hX : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq s.2.1 oc)
    (hex : plainCover rq ∨ apply.leaseExactL s.2.2.ids rq s.2.1 oc) :
    oc.logAfter s.2.1 = (kvEntryOn γk.c0 ch s m).2.1 :=
  congrArg (fun s : OnState => s.2.1) (kv_after_cap γk A ch lm s m rq ht hd hdec hv hna hk hp γa hs hl hdet hch oc
    (by rw [apply.capOut_of_free _ hf]; exact hX) (fun _ => hex))

/-- The log after a revocation's outcome is the model's, at any cap (no revocation is refused). -/
theorem revoke_log_cap (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z γk.c0 < uint.Z m.index) (hr : apply.revokeKindOk rq) (γa : auth.AuthNames) (hs : List auth.AuthState)
    (hl : hs.getLast? = some s.1) (hlive : liveSt s.2.2.ids (mvcc.stateAfter s.2.1)) (h0 : W64 0 ∉ s.2.2.ids)
    (hdet : entryDetOn γk.c0 s m) (hch : ch = apply.alarmChain true (nsAt γk A) false) (oc : apply.Outcome)
    (hX : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq s.2.1 oc) :
    oc.logAfter s.2.1 = (kvEntryOn γk.c0 ch s m).2.1 := by
  have hf : apply.capFree (nsAt γk A) rq :=
    fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hr.1))
  rw [kvEntryOn_free γk A ch s m rq hdec (not_cappedAt_of_free hf) hch]
  exact congrArg (fun s : OnState => s.2.1) (outcomeOn_eq _ _ _ _ m hdet
    (outcomeOn_of_kvOutL_revoke γk.c0 s m rq ht hd hdec hv hr.2.1 hr.1 γa hs hl hlive h0 oc hX))

/-- **`Apply` on a plain KV entry, at any cap** (`kvOn_after_kv`). -/
theorem kvOn_after_cap (γk : KVNames) (A : List EntryModel) (lm : lease.Mode) (st : auth.AuthState) (lt : LeaseTable)
    (x x' : apply.ApplyKV) (m : EntryModel) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z γk.c0 < uint.Z m.index) (hna : apply.needAdminPermission rq = false)
    (hk : apply.isKVKind (apply.dispatchKind rq) = true) (hp : plainReqL lm rq)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hdet : entryDetOn γk.c0 (st, x.log, lt) m) (hch : x.chain = apply.alarmChain true (nsAt γk A) false)
    (hstep : apply.applyStep rq true x x' out)
    (hout : ∀ o b, out = .dispatched o b →
      apply.capOut (nsAt γk A) rq
          (apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log) o ∧
        (plainCover rq ∨ apply.leaseExactL lt.ids rq x.log o)) :
    x'.chain = x.chain ∧ (st, x'.log, lt) = kvEntryOn γk.c0 x.chain (st, x.log, lt) m := by
  have hns := (plainReqL_facts lm rq hp).1
  refine ⟨applyStep_chain_nonAlarm rq true x x' out
    (fun h => by rw [h] at hk; simp [apply.isKVKind] at hk) hstep, ?_⟩
  cases out with
  | skipped => obtain ⟨hn, -⟩ := hstep; rw [hns] at hn; cases hn
  | rejected => obtain ⟨hn, -⟩ := hstep; rw [hna] at hn; cases hn
  | dispatched o b =>
    obtain ⟨-, -, hlog, -⟩ := hstep
    obtain ⟨hX, hex⟩ := hout o b rfl
    rw [hlog]
    exact kv_after_cap γk A x.chain lm (st, x.log, lt) m rq ht hd hdec hv hna hk hp γa hs hl hdet hch o hX (fun _ => hex)

/-- **`Apply` on a revocation entry, at any cap** (`revokeOn_after`). -/
theorem revokeOn_after_cap (γk : KVNames) (A : List EntryModel) (st : auth.AuthState) (lt : LeaseTable)
    (x x' : apply.ApplyKV) (m : EntryModel) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z γk.c0 < uint.Z m.index) (hr : apply.revokeKindOk rq)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hlive : liveSt lt.ids (mvcc.stateAfter x.log)) (h0 : W64 0 ∉ lt.ids)
    (hdet : entryDetOn γk.c0 (st, x.log, lt) m) (hch : x.chain = apply.alarmChain true (nsAt γk A) false)
    (hstep : apply.applyStep rq true x x' out)
    (hout : ∀ o b, out = .dispatched o b →
      apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log o) :
    x'.chain = x.chain ∧ ∃ o b lt', out = .dispatched o b ∧
      (st, x'.log, lt') = kvEntryOn γk.c0 x.chain (st, x.log, lt) m ∧
      ((o = .rejected .auth ∧ lt' = lt) ∨ (∃ l ns, o = .applied l ns ∧ lt' = backendTable rq lt)) := by
  have hka : apply.dispatchKind rq ≠ .alarm := by rw [hr.1]; decide
  have hf : apply.capFree (nsAt γk A) rq :=
    fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hr.1))
  have hu := applyStep_uncap _ rq x x' out hka (fun h => by rw [hr.1] at h; cases h) hf hch hstep
  obtain ⟨-, o, b, lt', ho, he, hc⟩ := revokeOn_after γk.c0 st lt (onBase x) (onBase x') m rq out ht hd hdec hv hr γa hs hl
    hlive h0 hdet rfl hu hout
  refine ⟨applyStep_chain_nonAlarm rq true x x' out hka hstep, o, b, lt', ho, ?_, hc⟩
  rw [kvEntryOn_free γk A x.chain _ m rq hdec (not_cappedAt_of_free hf) hch]
  exact he

/-- **The auth-on table after an entry**, by the apply thread's chain. -/
theorem appliedTableM_snoc_chain (γr : ReadNames) (A : List EntryModel) (m : EntryModel) (ch : apply.Chain)
    (hns : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv (γr.raft.pre ++ A)) m)
    (hch : ch = kvChainAt γr.kv (γr.raft.pre ++ A)) (hch0 : γr.kv.ch0 = apply.alarmChain true false false) :
    appliedTableM γr (A ++ [m]) = (kvEntryOn γr.kv.c0 ch (kvFold γr.kv (γr.raft.pre ++ A)) m).2.2 := by
  rw [appliedTableM_true_snoc, maskEntry_of_not hns, hch, kvChainAt_alarmChain _ _ hch0, kvEntryOn_alarmChain, ← hch0]

/-- An entry that is no alarm keeps the raised types. -/
theorem nsAt_snoc_noAlarm (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (hdec : apply.irrDecode m.data = some rq) (hk : apply.dispatchKind rq ≠ .alarm) : nsAt γk (A ++ [m]) = nsAt γk A := by
  unfold nsAt kvAlarms
  rw [alarmsAfter_snoc, alarmEntryStep_noAlarm γk.c0 _ m (fun _ _ rq' h => by rw [hdec] at h; cases h; exact hk)]

theorem alarmBk_reqApply_congr {S S' : AlarmSet} (h : alarmBk S = alarmBk S') (a : apply.AlarmModel) :
    alarmBk (alarmReqApply S a) = alarmBk (alarmReqApply S' a) := by
  unfold alarmReqApply
  repeat' split
  all_goals first | exact h | exact alarmBk_raise_congr h _ | exact alarmBk_clear_congr h _

/-- **The chain after an alarm entry is the log's** (`uberApplier.Alarm`'s `restoreAlarms`, `uber_applier.go:227-235`). -/
theorem chainAfter_alarmEntry (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (rs : apply.RestM) (c c' : apply.Chain) (hch0 : γk.ch0 = apply.alarmChain true false false)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq) (hal : alarmPropOk rq)
    (hv : uint.Z γk.c0 < uint.Z m.index) (hns : ∀ p ∈ kvAlarms γk.c0 A, p.2 = alarmTyNoSpace)
    (hrs : rs.bk.lookup go!"alarm" = some (alarmBk (kvAlarms γk.c0 A))) (hc : c = kvChainAt γk A)
    (h : apply.chainAfterAt rq true rs c c') : c' = kvChainAt γk (A ++ [m]) := by
  obtain ⟨hk, -, -, a, ha, hact⟩ := hal
  unfold apply.chainAfterAt at h
  rw [if_pos ⟨rfl, hk⟩] at h
  obtain ⟨am, S, ham, hS, h⟩ := h
  rw [ha] at ham; cases ham
  have hbk : alarmBk (kvAlarms γk.c0 A) = alarmBk S := Option.some.inj (hrs.symm.trans hS)
  have hsnoc := kvAlarms_snoc_alarm γk.c0 A m ht hd hdec hk ha hv
  rcases h with ⟨h1, h2, rfl⟩ | ⟨-, rfl⟩
  · rw [hc]; unfold kvChainAt; rw [hsnoc, alarmReqApply_other _ _ h1 h2]
  · have hcr : alarmHas (alarmReqApply (kvAlarms γk.c0 A) a) alarmTyCorrupt = false :=
      alarmHas_corrupt_of_noSpaceOnly (apply.alarmReqApply_noSpace hact hns)
    have hon : c.authOn = true := by rw [hc, kvChainAt_authOn, hch0]; rfl
    rw [kvChainAt_snoc_alarm γk A m hch0 ht hd hdec hk ha hv hcr, hon,
      alarmHas_congr (alarmBk_reqApply_congr hbk a), alarmHas_congr (alarmBk_reqApply_congr hbk a)]

/-- **The apply thread's chain is the start's, or the capped one over it.** -/
theorem applied_chain_cap (γk : KVNames) (A : List EntryModel) (ch : apply.Chain)
    (hch0 : γk.ch0 = apply.alarmChain true false false) (h : ch = kvChainAt γk A) :
    ch = apply.alarmChain true (nsAt γk A) false :=
  h.trans (kvChainAt_alarmChain γk A hch0)

/-- `applied_chain_cap`, as the admin and query triples take it. -/
theorem applied_chain_or (γk : KVNames) (A : List EntryModel) (ch : apply.Chain) (on : Bool) (hon : on = true)
    (h : ch = apply.alarmChain true (nsAt γk A) false) :
    ch = apply.baseChain on ∨ ch = .capped (apply.baseChain on) := by
  subst hon; rw [h]
  cases nsAt γk A
  · left; rfl
  · right; rfl

/-- **`Apply` on an alarm entry**: the log kept, the chain the log's after it. -/
theorem alarm_after (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel) (rs : apply.RestM)
    (x x' : apply.ApplyKV) (out : apply.ApplyOut) (hch0 : γk.ch0 = apply.alarmChain true false false)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq) (hal : alarmPropOk rq)
    (hv : uint.Z γk.c0 < uint.Z m.index) (hns : ∀ p ∈ kvAlarms γk.c0 A, p.2 = alarmTyNoSpace)
    (hrs : rs.bk.lookup go!"alarm" = some (alarmBk (kvAlarms γk.c0 A))) (hc : x.chain = kvChainAt γk A)
    (hstep : apply.applyStep rq true x x' out)
    (h : ∀ o sk, out = .dispatched o sk → apply.chainAfterAt rq true rs x.chain x'.chain) :
    x'.log = x.log ∧ x'.chain = kvChainAt γk (A ++ [m]) := by
  cases out with
  | skipped => obtain ⟨hn, -⟩ := hstep; rw [hal.2.2.1] at hn; cases hn
  | rejected => obtain ⟨hn, -⟩ := hstep; rw [hal.2.1] at hn; cases hn
  | dispatched o sk =>
    refine ⟨?_, chainAfter_alarmEntry γk A m rq rs x.chain x'.chain hch0 ht hd hdec hal hv hns hrs hc (h o sk rfl)⟩
    obtain ⟨-, hds, hlog, -⟩ := hstep
    unfold apply.dispatchStep at hds
    rw [hal.1] at hds
    simp [apply.preV3Kind, apply.storeKind] at hds
    rw [hlog]; exact hds

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- **The latest-state certificates where every admitted outcome leaves the log `l`**, which has the raft witness. -/
theorem certPreVW_of_log (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames) (hNx : E.Nx = kvNxOn γ γk)
    (c : apply.Chain) (rq : apply.IRRModel) (log l : mvcc.Log) (X : apply.Outcome → Prop)
    (h : ∀ oc, X oc → oc.logAfter log = l) :
    kvNxOn (GF := GF) γ γk l ∗ □ E.NxT l ⊢ apply.certPreVW true E c rq log X := by
  simp only [apply.certPreVW, ↓reduceIte]
  iintro ⟨#Hc, #HcT⟩
  iunfold apply.certPreW
  iintro !> %oc %hy
  rw [h oc hy.2, hNx]
  isplitl []
  · iexact Hc
  · iexact HcT

end lemmas

end EtcdGrove
end Perennial
