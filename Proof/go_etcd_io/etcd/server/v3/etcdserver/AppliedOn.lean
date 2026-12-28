/-
**The apply thread's state in the auth mode `on`** (the auth plan's E3i, 2026-10-27; E3f's
blocker 3). Lean-first (no Rocq counterpart).

The applied index's invariant (`srvAppliedInv`) records every applied log as the KV model of the
committed raft log through its index (`kvLogsOk`, `kvLogAt`): the mode-`off` model (`kvModel`). In
the mode `on` the model is the auth-aware one (`kvModel` from the server's start state; since
N2, 2026-11-29, that is `kvModel` itself), so the invariant, its lower bounds and the apply thread's deposit (`applied_predeposit`)
get mode-indexed counterparts, each today's at `false` by definition (`…M_false`, `rfl`): what the
apply thread, the readers and the proposers in the mode `on` read.

Then the server as the apply thread sees it (`isServer`): `isServerM`, with the wait in the mode
(`waitInvM`, E3b) and the atomics' row in the mode (`srvAtomicsM`: `srvAppliedInvM` and
`srvKVInvsU`, E2w's `srvKVInvs` at `true`); and the apply thread's applier state with auth on
(`srvApplyKVOn`): `srvApplyKV` with the auth resource at the model's latest auth state
(`srvAuthApplyResB`, E3c/E3l) and the base applier's auth layer (`srvUberBase`, E3k; E3o), from
which the server applier's latest-state facts (`apply.uberKVL`, E2y; `apply.uberAuthStepsL`, E3c)
are derived.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeReg
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVApplyOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthApplyRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnKVL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPairLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FieldsOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section applied
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

theorem kvLogsOkM_insert (γr : ReadNames) (M : GMap w64 mvcc.Log) (v : w64)
    (L : mvcc.Log) :
    kvLogsOkM (GF := GF) γr M ∗ kvLogAtM γr v L ⊢ kvLogsOkM γr (M.insert v L) := by
  unfold kvLogAtM
  iunfold kvLogsOkM
  iintro ⟨⟨%Lb, #Hlb, %Hm⟩, ⟨%A, #HA, %Ha⟩⟩
  ihave %Hc := srvRLogLb_prefix γr.raft A Lb $$ [HA Hlb]
  · iframe HA Hlb
  rcases Hc with h | h
  · iexists Lb
    iframe Hlb
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · exact ⟨A, h, Ha.1, Ha.2⟩
    · exact Hm k L' hk
  · iexists A
    iframe HA
    ipureintro
    intro k L' hk
    rw [GMap.lookup_insert_Some] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨-, hk⟩
    · exact ⟨A, List.prefix_refl _, Ha.1, Ha.2⟩
    · obtain ⟨A', h1, h2, h3⟩ := Hm k L' hk
      exact ⟨A', h1.trans h, h2, h3⟩

/-- `kvLogsOkM_insert` under `kvLogsPubM` (E3u; the current applied index unchanged). -/
theorem kvLogsPubM_insert (E : apply.AEnv GF) (γr : ReadNames) (M : GMap w64 mvcc.Log)
    (a v : w64) (L : mvcc.Log) :
    kvLogsPubM (GF := GF) E γr M a ∗ kvLogAtM γr v L ⊢ kvLogsPubM E γr (M.insert v L) a := by
  iintro ⟨H, #HA⟩
  icases (kvLogsPubM_iff E γr M a).1 $$ H with ⟨#Hk, #Hp⟩
  iapply (kvLogsPubM_iff E γr _ a).2
  iframe Hp
  iapply kvLogsOkM_insert γr M v L $$ [Hk HA]
  iframe Hk HA

/-- **The log after the next entry, deposited ahead, in the mode** (`applied_predeposit`'s
counterpart): the apply thread deposits a log `L` extending its current one as the log applied
through `v' = v + 1`, `L` the mode's model of the committed raft log through `v'`. -/
theorem applied_predepositM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (v v' : w64) (L₀ L : mvcc.Log) (hv : uint.Z v' = uint.Z v + 1) (hp : L₀ <+: L) (c : w64) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvAppliedOwn γr v -∗ appliedLogAt γr v L₀ -∗
      kvLogAtM γr v' L -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr v' c ={⊤}=∗
      srvAppliedPre γr v v' L ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c := by
  iintro #Hinv Hown #HL₀ #HkA Hcl #Hnf
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v0, %Lc, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HLc, >#Hc, >#Hkl, >Hfl⟩
  iunfold srvAppliedOwn at Hown
  icases Hown with ⟨Hown, Hpo⟩
  ihave %Hag := monoNatAuthOwn_agree γr.applied _ _ _ _ $$ Hown Hauth
  have hv0 : v0 = v := by
    have h2 := Hag.2
    unfold uint.nat at h2
    exact (BitVec.eq_of_toNat_eq h2).symm
  subst hv0
  ihave %Hpg := ghostVar_agree γr.pend _ _ _ _ $$ Hpo Hp
  subst Hpg
  ihave %HLeq := appliedLogAt_agree γr v0 Lc L₀ $$ HLc HL₀
  subst HLeq
  ihave %HMv : iprop(⌜M.lookup v0 = some Lc⌝) $$ [HM]
  · iunfold appliedLogAt at HLc
    iapply ghost_map_lookup $$ HM HLc
  have hk : ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v0 := by
    intro k L' h
    rcases HMk.2.1 k L' h with h | ⟨h, -⟩
    · exact h
    · cases h
  have hfresh : M.lookup v' = none := by
    cases h : M.lookup v' with
    | none => rfl
    | some L' => have := hk v' L' h; omega
  imod ghost_map_insert_persist v' L hfresh $$ HM with ⟨HM, #HLv'⟩
  imod ghostVar_update_halves true γr.pend false false $$ Hpo Hp with ⟨Hpo, Hp⟩
  ihave #Hkl' := kvLogsPubM_insert E γr M v0 v' L $$ [Hkl HkA]
  · iframe Hkl HkA
  icases appliedFloor_set E γr v0 v0 v' c false true (by omega) $$ [Hfl Hcl] with ⟨Hfl, Hcl⟩
  · iframe Hfl Hcl Hnf
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, v0, Lc, M.insert v' L, true
    iframe Hat Hauth HM Hp HLc Hc Hkl' Hfl
    ipureintro
    refine ⟨HMk.1, ?_, appliedMonoMap_insert M v0 v' Lc L hk HMk.2.2 HMv hp (by omega)⟩
    intro k L' h
    rw [GMap.lookup_insert_Some] at h
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · exact Or.inr ⟨rfl, hv⟩
    · exact Or.inl (hk k L' h)
  imodintro
  iframe Hcl
  iunfold srvAppliedPre
  iframe Hown Hpo
  isplitr
  · iunfold appliedLogAt; iexact HLv'
  ipureintro; exact hv

/-- **The ghost applied index jumps, in the mode** (`applied_jump`'s counterpart, a snapshot's
install): with the auth state at `i` published (`appliedPubM`: with auth on, the state after the
image's log, `srvApplyKVOn_appliedPub`), the apply thread raises the ghost index to `i` and
publishes `L`, the mode's KV model of the committed log through `i`. -/
theorem applied_jumpM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (a i : w64)
    (L₀ L : mvcc.Log) (hi : uint.Z a < uint.Z i) (hp : L₀ <+: L) (c : w64) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvAppliedOwn γr a -∗ appliedLogAt γr a L₀ -∗
      kvLogAtM γr i L -∗ srvApi.kvLogLb E.γs L -∗ appliedPubM E γr i -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr i c ={⊤}=∗
      srvAppliedOwn γr i ∗ appliedAtLeast γr i ∗ appliedLogAt γr i L ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c := by
  iintro #Hinv Hown #HL₀ #HkA #HcL #Hpub Hcl #Hnf
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v0, %Lc, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HLc, >#Hc, >#Hkl, >Hfl⟩
  iunfold srvAppliedOwn at Hown
  icases Hown with ⟨Hown, Hpo⟩
  ihave %Hag := monoNatAuthOwn_agree γr.applied _ _ _ _ $$ Hown Hauth
  have hv0 : v0 = a := by
    have h2 := Hag.2
    unfold uint.nat at h2
    exact (BitVec.eq_of_toNat_eq h2).symm
  subst hv0
  ihave %Hpg := ghostVar_agree γr.pend _ _ _ _ $$ Hpo Hp
  subst Hpg
  ihave %HLeq := appliedLogAt_agree γr v0 Lc L₀ $$ HLc HL₀
  subst HLeq
  ihave %HMv : iprop(⌜M.lookup v0 = some Lc⌝) $$ [HM]
  · iunfold appliedLogAt at HLc
    iapply ghost_map_lookup $$ HM HLc
  have hk : ∀ k L', M.lookup k = some L' → uint.Z k ≤ uint.Z v0 := by
    intro k L' h
    rcases HMk.2.1 k L' h with h | ⟨h, -⟩
    · exact h
    · cases h
  have hfresh : M.lookup i = none := by
    cases h : M.lookup i with
    | none => rfl
    | some L' => have := hk i L' h; omega
  imod ghost_map_insert_persist i L hfresh $$ HM with ⟨HM, #HLi⟩
  ihave #Hkl' := kvLogsPubM_insert E γr M v0 i L $$ [Hkl HkA]
  · iframe Hkl HkA
  ihave #Hkl'' := kvLogsPubM_move E γr (M.insert i L) v0 i $$ [Hkl' Hpub]
  · iframe Hkl' Hpub
  imod monoNat_halves_update γr.applied (uint.nat v0) (uint.nat i) (by word) $$ Hown Hauth
    with ⟨Hown, Hauth, #Hlb⟩
  icases appliedFloor_set E γr v0 i i c false false ⟨Int.le_refl _, fun h => by cases h⟩ $$ [Hfl Hcl]
    with ⟨Hfl, Hcl⟩
  · iframe Hfl Hcl Hnf
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, i, L, M.insert i L, false
    iframe Hat Hauth HM Hp HcL Hkl'' Hfl
    isplitr
    · ipureintro
      refine ⟨by omega, ?_, appliedMonoMap_insert M v0 i Lc L hk HMk.2.2 HMv hp hi⟩
      intro k L' h
      rw [GMap.lookup_insert_Some] at h
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · exact Or.inl (Int.le_refl _)
      · exact Or.inl (by have := hk k L' h; omega)
    iunfold appliedLogAt; iexact HLi
  imodintro
  iframe Hcl
  iunfold srvAppliedOwn
  iframe Hown Hpo
  iunfold appliedAtLeast
  iframe Hlb
  iunfold appliedLogAt; iexact HLi
/-- **The apply thread's floor at its applied log** (#90 S7b, pg34; for `applied_predepositM`/`applied_jumpM`):
the apply thread's rest at the applied log `A` (`srvRestM`, its `¼` of `γcl` at `srvClaimM γr A`) and `A` committed,
through the index `i`: the `¼` lent, T3′'s floor at `i`, and the rest back for the `¼`. -/
theorem srvRestM_floor (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length) :
    srvRestM (GF := GF) E γr k0 A ∗ srvRLogLb γr.raft A ⊢
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) ∗ claimFloor γr i (srvClaimM γr A) ∗
        (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) -∗ srvRestM E γr k0 A) := by
  have hs : A.length < 2 ^ 64 := by
    have h2 : uint.Z γr.raft.ai0 ≥ 0 := by word
    have h3 : uint.Z i < 2 ^ 64 := by word
    omega
  iintro ⟨HR, #HA⟩
  iunfold srvRestM at HR
  icases HR with ⟨HB, Hch, Htag⟩
  iunfold apply.claimHalf at Hch
  icases Hch with ⟨Hq, Hck, Hok, Hle⟩
  iframe Hq
  isplitr
  · iapply claimFloor_of_log γr i (srvClaimM γr A) A hi hs (by unfold srvClaimM; exact Int.le_refl _) $$ HA
  iintro Hq
  iunfold srvRestM
  iframe HB Htag
  iunfold apply.claimHalf
  iframe Hq Hck Hok Hle

end applied

section server
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The server's atomics in the mode `on`** (`srvAtomics` at `false`): the applied index's
invariant over the mode's model (`srvAppliedInvM`) and the KV invariants in the mode
(`srvKVInvsU`). -/
def srvAtomicsM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(srvAppliedInvM s E γr ∗
    inv srvN (∃ v : w64, sync.atomic.ownUint64 (srvTermAddr s) (DFrac.own 1) v) ∗
    srvKVInvsU s E γr)

instance srvAtomicsM_persistent (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvAtomicsM (GF := GF) s E γr) := by
  unfold srvAtomicsM; infer_instance


/-- The lessor tied to the apply thread's current backend. The lease bucket
and the lessor address belong to the same server generation. -/
def srvLeaseSite (s : Loc) (E : apply.AEnv GF) : IProp GF :=
  iprop(∃ (d : mvcc.KBReal) (al ast lp cl : Loc) (u : w64 → Option (List GoString)),
    ⌜E.BkTie = srvBkTie d ∧ mvcc.leaseParams d.P ∧
      srvRestShape E d.γB cl (srvObjsOn al ast lp cl d.be u)⌝ ∗
    -- (#89 piece E, 2026-12-24) the server's alarm store, the one the rest resource ties to its alarm bucket
    srvAlarmStoreAddr s ↦□ al ∗
    srvLessorAddr s ↦□ lease.lessorIface lp ∗
    lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗ lease.lessorCfg lp ∗
    lease.lF go!"minLeaseTTL" lp ↦□ E.mt ∗
    □ (⌜E.lm ≠ .none⌝ -∗ srvRevokeReg E d))

instance srvLeaseSite_persistent (s : Loc) (E : apply.AEnv GF) :
    Persistent (srvLeaseSite (GF := GF) s E) := by
  unfold srvLeaseSite; infer_instance

theorem srvLeaseSite_revokeReg (s : Loc) (E : apply.AEnv GF) (d : mvcc.KBReal)
    (hb : E.BkTie = srvBkTie d) : srvLeaseSite s E ⊢ □ (⌜E.lm ≠ .none⌝ -∗ srvRevokeReg E d) := by
  iunfold srvLeaseSite
  iintro ⟨%dn, %al, %ast, %lp, %cl, %u, %hn, -, -, -, -, -, #Hreg⟩
  obtain rfl := srvBkTie_inj dn d (hn.1.symm.trans hb)
  iexact Hreg

/-- **The apply thread's view of the server in the mode `on`** (`isServer` at `false`): the
fields with the wait in the mode (`srvFieldsAtM`) and the atomics in the mode (`srvAtomicsM`). -/
def isServerM (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF := fun _ => iprop(True))
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    -- (D1b, 2026-12-14; ledger) the batch-lock data family (`srvFieldsAtM`'s)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 held family, layer 2") the hook lock's held family (`srvBeHooked`'s; default the lock's)
    (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    IProp GF :=
  iprop(⌜ρ.rd = γr⌝ ∗ isServerCI s γ ci γr.raft.raft.cl TRow.triv Lk CIP ∗
    srvLatePub ρ.lw γr E ∗ (∃ v : SrvFields, srvFieldsAtM s γ ci γr.raft.raft.cl TM E ρ v Pf PrW HkS TMs TMh) ∗
    srvAtomicsM s E γr ∗ srvGenAt s E ρ ∗ srvRaftNode s ρ.raft ∗
    -- (the backend-auth-split stage, 2026-11-02) `isServer`'s thread bound
    ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (no-mode N3 m5a) every server runs the auth applier (`NewServer.spec`'s `E.authMode = .on γa`)
    ⌜E.authMode.isOn = true⌝ ∗ srvLeaseSite s E)

instance isServerM_persistent (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF)
    (Lk : TLink GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF)
    [∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] (TMs : TMFam GF) (TMh : ApplyNames → TMFam GF) :
    Persistent (isServerM s γ ci TM E ρ γr Pf Lk PrW CIP HkS TMs TMh) := by
  unfold isServerM; infer_instance

/-- (no-mode N3 m5a) **A server runs with auth on.** -/
theorem isServerM_isOn (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ ⌜E.authMode.isOn = true⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, -, -, -, -, -, %h, -⟩
  ipureintro; exact h

/-- (no-mode N3 m5a) **No server runs with auth off**: an `isServerM` at a mode-off environment is
absurd (the `AuthC.off` arms). -/
theorem isServerM_off (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (P : IProp GF) (h : E.authMode.isOn = false)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ P := by
  iintro #H
  ihave %h' := isServerM_isOn s γ ci TM E ρ γr Lk PrW CIP HkS TMs TMh $$ H
  rw [h] at h'; cases h'

/-- **The current backend's open-token names are the protocol's** (`srvBeHooked_names`). -/
theorem isServerM_names (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ ∃ B : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie B ∧ γ.ph.bopn = B.γB.opn ∧ γ.ph.bcls = B.γB.cls⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iapply srvBeHooked_names (PrW := PrW) (TMs := TMs) (TMh := TMh) $$ Hbh

/-- (#90 pg64) **The server's minimum lease TTL is its KV names'** (`srvEnvOk`'s `srvLpFix.mt`). -/
theorem isServerM_mt (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ ⌜E.mt = γr.kv.lt.mt⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨%hρ, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, %Henv, -⟩
  ipureintro
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := Henv
  rw [srvLpFix.mt h, ← hρ]

/-- (keepfix (c) step 1) **The hooks' `srvTermPos` at the server's cluster** (`srvRaftLogInv_termPos`, from the
KV invariants' raft log invariant, in either auth mode). -/
theorem isServerM_termPos (hTP : srvTermPos_of_cluster.law (GF := GF)) (s : Loc) (γ : ApplyNames)
    (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ srvTermPos γr.raft.raft.cl := by
  iintro #Hsrv
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hkvi⟩
  ihave #Hrl : srvRaftLogInv γr.raft $$ []
  · ihave #Hkvi' : srvKVInvs E γr $$ []
    · iapply srvKVInvsM_true; iexact Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨-, -, #H, -⟩; iexact H
  iapply srvRaftLogInv_termPos hTP γr.raft $$ Hrl

/-- **A committed entry's pair, at the server's view** (keepfix-d, row 7h): the entry closing a committed
prefix `L ++ [m]` of the server's log gives the consistent index's pair predicate of `(m.index, m.term)`
(`srvRLogLb_ciPair`, the start index from the KV invariants' `srvRaftLogInv`). -/
theorem isServerM_ciPair (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (L : List EntryModel) (m : EntryModel) (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ⊢ srvRLogLb γr.raft (L ++ [m]) -∗
      srvCIPair γr.raft.raft.cl m.index m.term := by
  iintro #Hsrv #HL
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hkvi⟩
  ihave #Hrl : srvRaftLogInv γr.raft $$ []
  · ihave #Hkvi' : srvKVInvs E γr $$ []
    · iapply srvKVInvsM_true; iexact Hkvi
    iunfold srvKVInvs at Hkvi'
    icases Hkvi' with ⟨-, -, #H, -⟩; iexact H
  ihave %hai := srvRaftLogInv_facts γr.raft $$ Hrl
  iapply srvRLogLb_ciPair γr.raft L m hai $$ HL

/-- **The server's atomics in the mode `on` from `start`'s construction premise** (E3k): the
applied index's invariant over the mode's model is allocated at the boot (`srvIndices_allocM`), so
`isServerBuiltOn` carries `srvAtomicsM`'s three invariants. -/
theorem srvAtomicsM_of_builtOn (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) :
    isServerBuiltOn (GF := GF) s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N ⊢
      srvAtomicsM s E γr := by
  unfold isServerBuiltOn srvAtomicsM
  iintro ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, #Hti, -⟩
  iframe Hai Hkvi Hti

/-- **The apply thread's applier state with auth on** at `x` and the model's auth state `st`
(`srvApplyKV`'s): the uber-applier with its base applier's auth layer at the server's store and
lessor (`srvUberBase`, what the latest-state triples come from: `srv_uberKVL_on`, and with the row's
admin steps `apply.uberAuthStepsL_of_base`), and the auth resource at `st` (`srvAuthApplyResB`: the
store's history's latest state is the model's). E3o: the latest-state triples are derived where
they are used rather than carried (until E3o this row named them, for families the construction
did not yet fix); `applyBuiltOn` holds the same parts; (2026-11-04) the range deleter, as
`srvApplyKV`'s. -/
def srvApplyKVOn (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) : IProp GF :=
  iprop(∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ srvUberBase s ua E Ch ∗ apply.applierFor ua E Ch ∗
    srvApplyKVW E Ch ua x ∗ B ∗ revAuth E x.log ∗ srvAuthApplyResB s E st ∗
    (∃ (w : GoInterface) (RD : IProp GF), srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) ∗ RD) ∗
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ))

/-- **The apply thread's applier state in the mode `on`** (the auth-mode merge's step 1,
2026-10-29): `srvApplyKV` off (the auth state `st` unused), `srvApplyKVOn` on. -/
def srvApplyKVM (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) : IProp GF :=
  srvApplyKVOn s E γw γA lw x st B Ch


theorem srvApplyKVM_true (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) (B : IProp GF) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    srvApplyKVM (GF := GF) s E γw γA lw x st B Ch = srvApplyKVOn s E γw γA lw x st B Ch :=
  rfl

/-- **The KV model's applied state in the mode `on`** (step 1): `kvApplied` off (the start's auth
state `st₀` and the latest `st` unused), `kvAppliedOn` on, at the model's table (auth-lease S3a). -/
def kvAppliedM (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (x : apply.ApplyKV) (st : auth.AuthState) : IProp GF :=
  kvAppliedOn γ γk A x st (kvLeases γk A)


/-- **The applied auth state is the applied log's** (`kvAppliedOn`'s model). -/
theorem kvAppliedOn_sa (γr : ReadNames) (A : List EntryModel) (x : apply.ApplyKV)
    (sa : auth.AuthState) :
    kvAppliedOn (GF := GF) γr.raft γr.kv A x sa (kvLeases γr.kv A) ⊢
      kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ ⌜sa = kvAuth γr.kv A⌝ := by
  iintro H
  iunfold kvAppliedOn at H
  icases H with ⟨Hl, %Hch⟩
  iunfold kvAppliedLOn at Hl
  icases Hl with ⟨H1, H2, H3, %He⟩
  isplitl
  · iunfold kvAppliedOn; iunfold kvAppliedLOn; iframe H1 H2 H3; ipureintro; exact ⟨He, Hch⟩
  ipureintro
  unfold kvAuth
  rw [← He]

theorem kvAppliedM_true (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (x : apply.ApplyKV) (st : auth.AuthState) :
    kvAppliedM (GF := GF) γ γk A x st = kvAppliedOn γ γk A x st (kvLeases γk A) :=
  rfl

end server

section offlemma
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

open Iris.ProofMode in
/-- **The mode-off apply thread is in an environment with auth off** (the auth-mode merge,
2026-10-29: what a mode-off caller passes to a merged spec's `E.authOn = false`): the KV
invariant's start chain has the auth layer off (`kvInv_ch0_off`), the applier state's chain is it
(`kvApplied`), and the applier's chain's auth layer is the environment's (`applyKV_authOn`). -/
theorem authOn_false_of_off (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γw : GName) (x : apply.ApplyKV)
    (A : List EntryModel) :
    isServer (GF := GF) s γ ci TM E ρ γr ∗ srvApplyKV s E γw γA lw x ∗ kvApplied γr.raft γr.kv A x ={⊤}=∗
      ⌜E.authOn = false⌝ ∗ srvApplyKV s E γw γA lw x ∗ kvApplied γr.raft γr.kv A x := by
  iintro ⟨#Hsrv, Hkv, Hka⟩
  iunfold isServer at Hsrv
  icases Hsrv with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomics at Hat
  icases Hat with ⟨-, -, Hki⟩
  iunfold srvKVInvsOff at Hki
  icases Hki with ⟨#Hki, -⟩
  imod (kvInv_ch0_off γr.raft γr.kv) $$ Hki with %Hch
  iunfold srvApplyKV at Hkv
  icases Hkv with ⟨%ua, Hua, Hap, Hakv, Hrest⟩
  icases srvApplyKVW_authOn E ua x $$ Hakv with ⟨Hakv, %Hc⟩
  iunfold kvApplied at Hka
  icases Hka with ⟨Hka, %Hx⟩
  imodintro
  isplitr
  · ipureintro
    rw [← Hc, Hx.1, kvChainAt_authOn, Hch, apply.alarmChain_authOn]
  isplitl [Hua Hap Hakv Hrest]
  · iunfold srvApplyKV
    iexists ua
    iframe Hua Hap Hakv; iexact Hrest
  iunfold kvApplied
  iframe Hka
  ipureintro; exact Hx

/-- **With the mode-`off` start state, auth is off** (`authOn_false_of_off`'s reasoning at the apply
thread's start, `kvRun`; the auth-mode merge, 2026-10-29: `start`'s reader view's gated row). -/
theorem authOn_false_of_run (E : apply.AEnv GF) (γr : ReadNames) (ua : GoInterface)
    (x : apply.ApplyKV) (ai₀ c₀ : w64) (A : List EntryModel) :
    srvKVInvsOff (GF := GF) E γr ∗ srvApplyKVW E (srvApi.srvChan γA lw) ua x ∗ kvRun γr ai₀ c₀ A x ={⊤}=∗
      ⌜E.authOn = false⌝ ∗ srvApplyKVW E (srvApi.srvChan γA lw) ua x ∗ kvRun γr ai₀ c₀ A x := by
  iintro ⟨#Hki, Hakv, Hkr⟩
  iunfold srvKVInvsOff at Hki
  icases Hki with ⟨#Hki, -⟩
  imod (kvInv_ch0_off γr.raft γr.kv) $$ Hki with %Hch
  icases srvApplyKVW_authOn E ua x $$ Hakv with ⟨Hakv, %Hc⟩
  iunfold kvRun at Hkr
  icases Hkr with ⟨Hka, %Hr⟩
  iunfold kvApplied at Hka
  icases Hka with ⟨Hka, %Hx⟩
  imodintro
  isplitr
  · ipureintro
    rw [← Hc, Hx.1, kvChainAt_authOn, Hch, apply.alarmChain_authOn]
  iframe Hakv
  iunfold kvRun
  iunfold kvApplied
  iframe Hka
  ipureintro; exact ⟨Hx, Hr⟩

end offlemma


end EtcdGrove
end Perennial
