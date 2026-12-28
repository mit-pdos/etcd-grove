/-
**The apply thread's KV entry in the auth mode `on`: the certificates it can give** (the auth plan's
E3f, 2026-10-27; `notes/decisions.md`, "E3f of the auth plan"). Lean-first (no Rocq counterpart).

`apply.Apply` asks of a KV entry the certificates of the logs its outcomes leave (`certPre`, what
the store's writer mints a revision's token on). With auth on, the auth chain's relation admits the
write whatever the latest state says (the auth layer's mode-generic triples decide at some recorded
state), but the apply thread certifies only the mode-`on` model's log after the entry
(`kv_applied_step_on`), which a write the latest state refuses is not. So the latest-state triples
ask only the certificates of the outcomes their verdict admits (`apply.certPreW`, `kvOutL`), and
those the apply thread gives: such an outcome is the model's (`outcomeOn_of_kvOutL`, `outcomeOn_eq`
at a determinate entry), whose log it certified (`kv_certPreW_on`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVOutcomeOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApply

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- A request that is no alarm keeps the chain through `apply.Apply`. -/
theorem applyStep_chain_nonAlarm (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) (hk : apply.dispatchKind rq ≠ .alarm) (h : apply.applyStep rq v3 x x' out) :
    x'.chain = x.chain := by
  cases out with
  | skipped => obtain ⟨-, rfl⟩ := h; rfl
  | rejected => obtain ⟨-, rfl⟩ := h; rfl
  | dispatched o skip =>
    obtain ⟨-, -, -, hc⟩ := h
    rcases hc with hc | ⟨-, hk', -⟩
    · exact hc
    · exact absurd hk' hk

/-- **After `apply.Apply` on a KV entry in the mode `on`, the apply thread's state is the model's**
(`apply.Apply.kvSpecL`'s post): a KV request of the auth-on log at the lease mode `lm` (auth-lease S3a2: a
leased put or transaction too) of the entry `m` above `c₀`, applied with `v3` at the start chain with auth on,
its dispatched outcome decided at the latest state of `hs` (whose latest state is the model's `st`) and, unless
plain, lease-exact at the model's table, determinate there: the chain kept, and the auth state and the log after
the model's step (`kvEntryOn`). -/
theorem kvOn_after_kv (lm : lease.Mode) (c₀ : w64) (st : auth.AuthState) (lt : LeaseTable) (x x' : apply.ApplyKV)
    (m : EntryModel) (rq : apply.IRRModel) (out : apply.ApplyOut)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z c₀ < uint.Z m.index) (hna : apply.needAdminPermission rq = false)
    (hk : apply.isKVKind (apply.dispatchKind rq) = true) (hp : plainReqL lm rq)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hdet : entryDetOn c₀ (st, x.log, lt) m) (hch : x.chain = apply.alarmChain true false false)
    (hstep : apply.applyStep rq true x x' out)
    (hout : ∀ o b, out = .dispatched o b →
      apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log o ∧
        (plainCover rq ∨ apply.leaseExactL lt.ids rq x.log o)) :
    x'.chain = x.chain ∧ (st, x'.log, lt) = kvEntryOn c₀ x.chain (st, x.log, lt) m := by
  have hns := (plainReqL_facts lm rq hp).1
  have hc := applyStep_chain_nonAlarm rq true x x' out
    (fun h => by rw [h] at hk; simp [apply.isKVKind] at hk) hstep
  refine ⟨hc, ?_⟩
  cases out with
  | skipped =>
    obtain ⟨hn, -⟩ := hstep; rw [hns] at hn; cases hn
  | rejected =>
    obtain ⟨hn, -⟩ := hstep; rw [hna] at hn; cases hn
  | dispatched o b =>
    obtain ⟨-, -, hlog, -⟩ := hstep
    obtain ⟨hk1, hex⟩ := hout o b rfl
    have ho := outcomeOn_of_kvOutLL lm c₀ (st, x.log, lt) m rq ht hd hdec hv hna hk hp γa hs hl o hk1 hex
    rw [hlog, hch]
    exact outcomeOn_eq c₀ _ (st, x.log, lt) _ m hdet ho

/-- (#89 P3, D1) **An outcome of the capped chain** is its refusal or the inner chain's. -/
theorem chainStep_capped_cases (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (oc : apply.Outcome)
    (h : apply.chainStep apply.backendStep (.capped c) rq log oc) :
    oc = .rejected .noSpace ∨ apply.chainStep apply.backendStep c rq log oc := by
  simp only [apply.chainStep] at h
  split at h
  · exact Or.inl h
  · split at h
    · exact h.1
    · exact Or.inr h

/-- (#89 P3, D1) **A request the capped applier refuses** has only its refusal as an outcome. -/
theorem chainStep_capped_refused (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log) (oc : apply.Outcome)
    (hr : apply.cappedRefuses rq = true)
    (h : apply.chainStep apply.backendStep (.capped c) rq log oc) : oc = .rejected .noSpace := by
  simp only [apply.chainStep] at h
  split at h
  · exact h
  · rename_i hk
    have hk' : apply.cappedRejects (apply.dispatchKind rq) = false := by simpa using hk
    unfold apply.cappedRefuses at hr
    rw [hk', Bool.false_or, Bool.and_eq_true] at hr
    split at h
    · have h2 := h.2 ((apply.rqTxnFitsB_iff rq).1 hr.2)
      rw [if_pos hr.1] at h2
      exact h2
    · rename_i htx
      exfalso
      have h1 := hr.1
      unfold apply.cappedRejectsRq at h1
      simp [hk', htx] at h1

end pure

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable [go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions] in
open Iris.ProofMode in
/-- **`kvOutLT`'s certificate at another live set that agrees when leases are granted** (auth-lease S3a2 §4:
the model's table and the server's `srvIds`). -/
theorem certPreVW_kvOutLT_tie (E : apply.AEnv GF) (v3 : Bool) (c : apply.Chain) (rq : apply.IRRModel)
    (log : mvcc.Log) (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : apply.Chain)
    (T T' : List w64) (h : E.lg = true → T = T') :
    apply.certPreVW v3 E c rq log (apply.kvOutLT M E.lg hs ai ci rq log T) ⊢
      apply.certPreVW v3 E c rq log (apply.kvOutLT M E.lg hs ai ci rq log T') := by
  cases v3
  · simp only [apply.certPreVW, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [apply.certPreVW, ↓reduceIte]
    iapply apply.certPreW_mono
    intro oc hy
    exact ⟨hy.1, fun hg => (h hg) ▸ hy.2 hg⟩

variable [go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions] in
open Iris.ProofMode in
/-- **`kvOutL`'s certificate is `kvOutLT`'s** (fewer outcomes; auth-lease S3a2: the revocation's). -/
theorem certPreVW_kvOutLT_other (E : apply.AEnv GF) (v3 : Bool) (c : apply.Chain) (rq : apply.IRRModel)
    (log : mvcc.Log) (M : auth.AuthMode) (hs : List auth.AuthState) (ai : auth.AuthInfoM) (ci : apply.Chain)
    (T : List w64) :
    apply.certPreVW v3 E c rq log (apply.kvOutL M hs ai ci rq log) ⊢
      apply.certPreVW v3 E c rq log (apply.kvOutLT M E.lg hs ai ci rq log T) := by
  cases v3
  · simp only [apply.certPreVW, Bool.false_eq_true, ↓reduceIte]; exact .rfl
  · simp only [apply.certPreVW, ↓reduceIte]
    iapply apply.certPreW_mono
    intro oc hy
    exact hy.1

/-- **The certificates a KV entry's latest-state outcomes need, in the mode `on`** (see the file
header): for a plain KV request of the entry `m` above `c₀`, at the start chain with auth on and
no alarm, determinate at the model's state `s` (whose auth part is the latest state of `hs`) (a
transaction's verdict on its own permissions by `txnVerdictOwn_of`, E3e), every outcome the verdict at the latest
state admits leaves the model's log after `m`, which has the mode's raft witness (strict M1,
2026-11-06: `kvNxOn`, which `srvKVInvs` ties `E.Nx` to, in place of the KV certificate `kvCert`
and mvcc's `certOk`, as `kv_certPre`). -/
theorem kv_certPreW_on (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (hNx : E.Nx = kvNxOn γ γk) (c₀ : w64)
    (s : OnState) (m : EntryModel) (rq : apply.IRRModel)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z c₀ < uint.Z m.index) (hna : apply.needAdminPermission rq = false)
    (hk : apply.isKVKind (apply.dispatchKind rq) = true) (hp : plainReqL γk.lm rq)
    (hlm : E.lg = false → γk.lm = .none)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (hdet : entryDetOn c₀ s m) :
    kvNxOn (GF := GF) γ γk (kvEntryOn c₀ (apply.alarmChain true false false) s m).2.1 ∗ □ E.NxT ((kvEntryOn c₀ (apply.alarmChain true false false) s m).2.1) ⊢
      apply.certPreW E (apply.alarmChain true false false) rq s.2.1
        (apply.kvOutLT (.on γa) E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq
          s.2.1 s.2.2.ids) := by
  iintro ⟨#Hc, #HcT⟩
  iunfold apply.certPreW
  iintro !> %oc %h
  have hex : plainCover rq ∨ apply.leaseExactL s.2.2.ids rq s.2.1 oc := by
    cases hg : E.lg
    · left
      have hp0 : plainReqL .none rq := by rw [← hlm hg]; exact hp
      exact ((plainReqL_none rq).1 hp0).1
    · right; exact h.2.2 hg
  have ho := outcomeOn_of_kvOutLL γk.lm c₀ s m rq ht hd hdec hv hna hk hp γa hs hl oc h.2.1 hex
  have he := outcomeOn_eq c₀ _ s _ m hdet ho
  have hlog : oc.logAfter s.2.1 = (kvEntryOn c₀ (apply.alarmChain true false false) s m).2.1 := by
    rw [← he]
  rw [hlog, hNx]
  isplitl []
  · iexact Hc
  · iexact HcT

/-- `kv_certPreW_on` with `v3` (`certPreVW`), the form `apply.Apply.kvSpecL` takes. -/
theorem kv_certPreVW_on (E : apply.AEnv GF) (γ : ServerRaftNames) (γk : KVNames)
    (hNx : E.Nx = kvNxOn γ γk) (c₀ : w64)
    (s : OnState) (m : EntryModel) (rq : apply.IRRModel)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : uint.Z c₀ < uint.Z m.index) (hna : apply.needAdminPermission rq = false)
    (hk : apply.isKVKind (apply.dispatchKind rq) = true) (hp : plainReqL γk.lm rq)
    (hlm : E.lg = false → γk.lm = .none)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some s.1)
    (hdet : entryDetOn c₀ s m) :
    kvNxOn (GF := GF) γ γk (kvEntryOn c₀ (apply.alarmChain true false false) s m).2.1 ∗ □ E.NxT ((kvEntryOn c₀ (apply.alarmChain true false false) s m).2.1) ⊢
      apply.certPreVW true E (apply.alarmChain true false false) rq s.2.1
        (apply.kvOutLT (.on γa) E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq
          s.2.1 s.2.2.ids) := by
  simp only [apply.certPreVW, ↓reduceIte]
  exact kv_certPreW_on E γ γk hNx c₀ s m rq ht hd hdec hv hna hk hp hlm γa hs hl hdet

/-- (#89 P3, D1) **The capped chain's certificates**: the inner chain's, and the log kept (its refusal's). -/
theorem certPreW_capped_of (E : apply.AEnv GF) (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log)
    (X : apply.Outcome → Prop) :
    apply.certPreW E c rq log X ∗ □ (E.Nx log ∗ E.NxT log) ⊢ apply.certPreW E (.capped c) rq log X := by
  iintro ⟨#H, #Hk⟩
  iunfold apply.certPreW at H
  iunfold apply.certPreW
  iintro !> %oc %hy
  rcases chainStep_capped_cases c rq log oc hy.1 with h | h
  · subst h
    have hl : (apply.Outcome.rejected .noSpace).logAfter log = log := rfl
    rw [hl]
    iexact Hk
  · iapply H $$ %oc %(⟨h, hy.2⟩)

/-- (#89 P3, D1) **The capped chain's certificates for a request it refuses**: the log kept. -/
theorem certPreW_capped_refused (E : apply.AEnv GF) (c : apply.Chain) (rq : apply.IRRModel) (log : mvcc.Log)
    (X : apply.Outcome → Prop) (hr : apply.cappedRefuses rq = true) :
    □ (E.Nx log ∗ E.NxT log) ⊢ apply.certPreW E (.capped c) rq log X := by
  iintro #Hk
  iunfold apply.certPreW
  iintro !> %oc %hy
  rw [chainStep_capped_refused c rq log oc hr hy.1]
  have hl : (apply.Outcome.rejected .noSpace).logAfter log = log := rfl
  rw [hl]
  iexact Hk

/-- **Before `apply.Apply` on a KV entry, in the mode `on`** (the apply thread's ghost step ahead of
the call, `kv_applied_step_on`): the next committed entry `m`, a KV request, is plain
(`plainCover`: the mode-`on` log's entries of a KV kind are), determinate at the apply thread's state, the chain the start's; the model's state after it certified, and so the certificates the
latest-state triple asks (`certPreVW`, `kv_certPreVW_on`). -/
theorem kv_entry_pre_on (E : apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) (m : EntryModel) (x : apply.ApplyKV) (st : auth.AuthState)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hk : apply.isKVKind (apply.dispatchKind rq) = true)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (hl : hs.getLast? = some st)
    (hlen : (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m).2.1.length < 2 ^ 63)
    (hNxT : E.NxT = E.Nx) :
    ⊢ srvKVInvs (GF := GF) E γr -∗ kvAppliedOn γr.raft γr.kv A x st (kvLeases γr.kv A) -∗
      srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainReqL γr.kv.lm rq ∧ apply.needAdminPermission rq = false ∧
        entryDetOn γr.kv.c0 (st, x.log, kvLeases γr.kv A) m ∧ x.chain = kvChainAt γr.kv A⌝ ∗
      apply.certPreVW true E x.chain rq x.log
        (apply.kvOutLT (.on γa) E.lg hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq
          x.log (kvLeases γr.kv A).ids) ∗
      kvAppliedLOn γr.raft γr.kv (A ++ [m]) (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m) := by
  iintro #Hinvs Ha #Hlb
  ihave #Hinvs' := Hinvs
  iunfold srvKVInvs at Hinvs'
  icases Hinvs' with ⟨-, -, -, -, -, -, %HNx, %Hrows, -⟩
  ihave #Hinvs0 := Hinvs
  iunfold srvKVInvs at Hinvs0
  icases Hinvs0 with ⟨#HkI0, -, #HrI0, -⟩
  -- (#89 P3, D1) the log before the entry, certified (what a capped refusal keeps)
  ihave %HlA : iprop(⌜(st, x.log, kvLeases γr.kv A) = kvFold γr.kv A⌝) $$ [Ha]
  · iunfold kvAppliedOn at Ha; icases Ha with ⟨Ha, -⟩
    iunfold kvAppliedLOn at Ha; icases Ha with ⟨-, -, -, %h⟩; ipureintro; exact h
  ihave #HlbA : srvRLogLb γr.raft A $$ []
  · iapply (srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append _ _)); iexact Hlb
  imod (kvInvOn_keysA γr A) $$ HkI0 HrI0 HlbA with %HkeysA0
  have hmA : kvModel γr.kv A = x.log := by unfold kvModel; rw [← HlA]
  ihave #Hc0 : kvNxOn γr.raft γr.kv x.log $$ []
  · iunfold kvNxOn; iexists A; iframe HlbA; ipureintro; exact ⟨hmA, hmA ▸ HkeysA0⟩
  imod kv_applied_step_on_ns E γr A m x st _ hlen
    (not_revokeSkipped_of_dec hdec (fun h => by simp [h, apply.isKVKind] at hk)) $$ Hinvs Ha Hlb with ⟨%Hp, Ha⟩
  obtain ⟨Hpl, hdet, hch, hch0, -⟩ := Hp
  -- (auth-lease S3a2) a KV request of the auth-on log at its lease mode (a leased put or transaction too;
  -- N3 m3a-ii: a compaction is no KV request)
  have hp : plainReqL γr.kv.lm rq := by
    rcases Hpl ht hd rq hdec with ((h1 | h | h | h | h) | h) | h | h
    · exact h1
    · exfalso; rw [h.2.1] at hk; simp [apply.isKVKind] at hk
    · exfalso; rw [h.2.1] at hk; simp [apply.isKVKind] at hk
    · exfalso; rw [h.1] at hk; simp [apply.isKVKind] at hk
    · exfalso; rw [h.1] at hk; simp [apply.isKVKind] at hk
    · exfalso
      obtain ⟨h, -⟩ := h
      unfold apply.adminKindOk at h
      split at h <;> rename_i hkd <;> simp_all [apply.isKVKind]
    · exfalso; rw [h.1.1] at hk; simp [apply.isKVKind] at hk
    · exfalso
      have h' := (authQueryOk_other rq h).2.2.2.2.2
      unfold apply.authKVKind at h'
      rw [hk] at h'; simp at h'
  have hna : apply.needAdminPermission rq = false := (plainReqL_facts _ rq hp).2.1
  have hlm : E.lg = false → γr.kv.lm = .none := fun hg => by
    rw [Hrows.1]; exact apply.AEnv.lm_of_lg_false hg
  ihave #Hinvs'' := Hinvs
  iunfold srvKVInvs at Hinvs''
  icases Hinvs'' with ⟨#HkI, -, #HrI, -⟩
  imod (kvInvOn_keysA γr (A ++ [m])) $$ HkI HrI Hlb with %Hkeys
  ihave #Hc : iprop(kvNxOn γr.raft γr.kv (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m).2.1) $$ [Ha]
  · iunfold kvAppliedLOn at Ha; icases Ha with ⟨#HA, -, -, %HAs⟩
    iunfold kvNxOn; iexists A ++ [m]; iframe HA; ipureintro; rw [HAs]; exact ⟨rfl, Hkeys⟩
  imodintro
  iframe Ha
  isplitr
  · ipureintro; exact ⟨hp, hna, hdet, hch⟩
  -- (#89 P3, D1) the log kept, certified: a capped refusal's outcome
  ihave #Hk0 : iprop(□ (E.Nx x.log ∗ E.NxT x.log)) $$ []
  · imodintro
    rw [hNxT, HNx]
    isplitl [] <;> iexact Hc0
  cases hns : alarmHas (kvAlarms γr.kv.c0 A) alarmTyNoSpace
  · -- no `NOSPACE` raised: the chain is the start's
    replace hch := hch.trans ((kvChainAt_noAlarm _ _ hns).trans hch0)
    ihave #Hc' : iprop(kvNxOn γr.raft γr.kv
        (kvEntryOn γr.kv.c0 (apply.alarmChain true false false) (st, x.log, kvLeases γr.kv A) m).2.1) $$ []
    · rw [← hch]; iexact Hc
    rw [hch]
    iapply kv_certPreVW_on E γr.raft γr.kv HNx γr.kv.c0 (st, x.log, kvLeases γr.kv A) m rq ht hd hdec hv hna hk hp
      hlm γa hs hl hdet
    iapply apply.nxPair_of E HNx hNxT
    iexact Hc'
  · -- `NOSPACE` raised: the capped chain
    have hcx : x.chain = .capped (apply.alarmChain true false false) := by
      rw [hch, kvChainAt, if_pos hns, hch0]
    cases hr : apply.cappedRefuses rq
    · -- not refused: the start chain's certificates for the entry as it is
      have hEq : kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m =
          kvEntryOn γr.kv.c0 (apply.alarmChain true false false) (st, x.log, kvLeases γr.kv A) m := by
        rw [hch, kvChainAt_alarmChain _ _ hch0, kvEntryOn_alarmChain]
        congr 1
        rcases capEntry_cases γr.kv.c0 (kvAlarms γr.kv.c0 A) m with hce | ⟨⟨-, -, -, -, rq', hd', hr'⟩, -⟩
        · exact hce
        · rw [hdec] at hd'; cases hd'; rw [hr] at hr'; cases hr'
      ihave #Hc' : iprop(kvNxOn γr.raft γr.kv
          (kvEntryOn γr.kv.c0 (apply.alarmChain true false false) (st, x.log, kvLeases γr.kv A) m).2.1) $$ []
      · rw [← hEq]; iexact Hc
      rw [hcx]
      simp only [apply.certPreVW, ↓reduceIte]
      iapply certPreW_capped_of
      iframe Hk0
      iapply kv_certPreW_on E γr.raft γr.kv HNx γr.kv.c0 (st, x.log, kvLeases γr.kv A) m rq ht hd hdec hv hna hk hp
        hlm γa hs hl hdet
      iapply apply.nxPair_of E HNx hNxT
      iexact Hc'
    · -- refused: only the refusal, the log kept
      rw [hcx]
      simp only [apply.certPreVW, ↓reduceIte]
      iapply certPreW_capped_refused E _ rq x.log _ hr
      iexact Hk0

/-- **After `apply.Apply` on a KV entry, in the mode `on`** (`kvOn_after_kv` on the apply thread's
ghost state): the model's state after `m`, certified ahead (`kv_entry_pre_on`), is the apply
thread's at its new state `x'`, at the same auth state `st`. -/
theorem kv_entry_post_on (γr : ReadNames) (A : List EntryModel)
    (m : EntryModel) (x x' : apply.ApplyKV) (st : auth.AuthState)
    (lt' : LeaseTable) (hc : x'.chain = x.chain)
    (hx : (st, x'.log, lt') = kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m)
    (hch : x.chain = kvChainAt γr.kv (A ++ [m])) (hcr : x'.crev = crevOf γr.kv (A ++ [m])) :
    kvAppliedLOn (GF := GF) γr.raft γr.kv (A ++ [m])
        (kvEntryOn γr.kv.c0 x.chain (st, x.log, kvLeases γr.kv A) m) ⊢
      kvAppliedOn γr.raft γr.kv (A ++ [m]) x' st (kvLeases γr.kv (A ++ [m])) := by
  rw [← hx]
  iintro Ha
  ihave %Heq : ⌜(st, x'.log, lt') = kvFold γr.kv (A ++ [m])⌝ $$ [Ha]
  · iunfold kvAppliedLOn at Ha; icases Ha with ⟨-, -, -, %h⟩; ipureintro; exact h
  have hl : kvLeases γr.kv (A ++ [m]) = lt' := by unfold kvLeases; rw [← Heq]
  rw [hl]
  iunfold kvAppliedOn
  iframe Ha
  ipureintro; exact ⟨by rw [hc, hch], hcr⟩

end lemmas

end EtcdGrove
end Perennial
