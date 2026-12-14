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
through `v' = v + 1`, `L` the mode's model of the committed raft log through `v'`. (B9) LT's mark moved to `v'`
by the step given (`srvRestM_floorLt`'s), the rest `R` given back. -/
theorem applied_predepositM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (v v' : w64) (L₀ L : mvcc.Log) (hv : uint.Z v' = uint.Z v + 1) (hp : L₀ <+: L) (c : w64) (R : IProp GF) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvAppliedOwn γr v -∗ appliedLogAt γr v L₀ -∗
      kvLogAtM γr v' L -∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr v' c -∗
      (ltMarkIf E γr v -∗ ltMarkIf E γr v' ∗ R) ={⊤}=∗
      srvAppliedPre γr v v' L ∗ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ R := by
  iintro #Hinv Hown #HL₀ #HkA Hcl #Hnf Hlt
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
  icases appliedFloor_set E γr v0 v0 v' c v' true R (by omega) (by rw [if_pos rfl]; omega) $$ [Hfl Hcl Hlt]
    with ⟨Hfl, Hcl, HR⟩
  · iframe Hfl Hcl Hnf Hlt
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
  iframe Hcl HR
  iunfold srvAppliedPre
  iframe Hown Hpo
  isplitr
  · iunfold appliedLogAt; iexact HLv'
  ipureintro; exact hv

/-- **The ghost applied index jumps, in the mode** (`applied_jump`'s counterpart, a snapshot's
install): with the auth state at `i` published (`appliedPubM`: with auth on, the state after the
image's log, `srvApplyKVOn_appliedPub`), the apply thread raises the ghost index to `i` and
publishes `L`, the mode's KV model of the committed log through `i`. (B9) LT's mark moved to `i` by the step given
(the restored lessor's anchor at `i`), the rest `R` given back. -/
theorem applied_jumpM (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (a i : w64)
    (L₀ L : mvcc.Log) (hi : uint.Z a < uint.Z i) (hp : L₀ <+: L) (c : w64) (R : IProp GF) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ srvAppliedOwn γr a -∗ appliedLogAt γr a L₀ -∗
      kvLogAtM γr i L -∗ srvApi.kvLogLb E.γs L -∗ appliedPubM E γr i -∗
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c -∗ claimFloor γr i c -∗
      (ltMarkIf E γr a -∗ ltMarkIf E γr i ∗ R) ={⊤}=∗
      srvAppliedOwn γr i ∗ appliedAtLeast γr i ∗ appliedLogAt γr i L ∗
        dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ R := by
  iintro #Hinv Hown #HL₀ #HkA #HcL #Hpub Hcl #Hnf Hlt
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
  icases appliedFloor_set E γr v0 i i c i false R ⟨Int.le_refl _, fun h => by cases h⟩
      (by rw [if_neg (by decide)]; omega) $$ [Hfl Hcl Hlt]
    with ⟨Hfl, Hcl, HR⟩
  · iframe Hfl Hcl Hnf Hlt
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
  iframe Hcl HR
  iunfold srvAppliedOwn
  iframe Hown Hpo
  iunfold appliedAtLeast
  iframe Hlb
  iunfold appliedLogAt; iexact HLi
/-- (#90 keepAliveOnce LT, B9; ledger Session 31, 4) **An anchor's certificate at the server's handle is its domain at
its index** (`ltPsi`, the saved predicate's agreement; a later, `ltDomAt` is timeless). -/
theorem ltCert_domAt (γl : GName) (γr : ReadNames) (x : lease.LtAnc) :
    lease.ltPsiPin (GF := GF) γl (ltPsi γr) ∗ lease.ltCert γl x ⊢ ▷ ltDomAt γr x.2.1 x.2.2 := by
  iintro ⟨#Hpin, #Hc⟩
  iunfold lease.ltPsiPin at Hpin
  iunfold lease.ltCert at Hc
  iunfold lease.ltCertAt at Hc
  icases Hpin with ⟨%γt, #Hp, #Hs⟩
  icases Hc with ⟨%γt', %Ψ, #Hp', #Hs', #HΨ⟩
  ihave %Eq := lease.lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst Eq
  ihave #Hag := saved_pred_agree γt.ψ DFrac.discard DFrac.discard (ltPsi γr) Ψ x.2 $$ Hs Hs'
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  icases Hiff with ⟨-, #Hfrom⟩
  ihave #H := Hfrom $$ HΨ
  iunfold ltPsi at H
  icases H with ⟨#H, -⟩
  iunfold ltDomAt
  iexact H

/-- **The apply thread's floor at its applied log** (#90 S7b, pg34; for `applied_predepositM`/`applied_jumpM`):
the apply thread's rest at the applied log `A` (`srvRestM`, its `¼` of `γcl` at `srvClaimM γr A`) and `A` committed,
through the index `i`: the `¼` lent, T3′'s floor at `i`, and the rest back for the `¼`. -/
theorem srvRestM_floor (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length) :
    srvRestM (GF := GF) E γr A ∗ srvRLogLb γr.raft A ⊢
      dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) ∗ claimFloor γr i (srvClaimM γr A) ∗
        (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) -∗ srvRestM E γr A) := by
  have hs : A.length < 2 ^ 64 := by
    have h2 : uint.Z γr.raft.ai0 ≥ 0 := by word
    have h3 : uint.Z i < 2 ^ 64 := by word
    omega
  iintro ⟨HR, #HA⟩
  iunfold srvRestM at HR
  icases HR with ⟨HB, Hch⟩
  iunfold apply.claimHalf at Hch
  icases Hch with ⟨Hq, Hck, Hpk, Hok, Hle⟩
  iframe Hq
  isplitr
  · iapply claimFloor_of_log γr i (srvClaimM γr A) A hi hs (by unfold srvClaimM; exact Int.le_refl _) $$ HA
  iintro Hq
  iunfold srvRestM
  iframe HB
  iunfold apply.claimHalf
  iframe Hq Hck Hpk Hok Hle

open Iris.ProofMode in
/-- (B9; ledger Session 32) **The apply thread's anchors lent** (`srvRestM_floorLt`): in a cluster that grants leases,
`srvLtAt`'s `ltOwn`, its last anchor's domain the live set `L` and its index at most the applied index, and the rest
back for it. -/
theorem srvLtAt_lend (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (L : List w64) (h : E.lg = true) :
    srvLtAt (GF := GF) E γr A L ⊢ ∃ (ans : List lease.LtAnc) (x : lease.LtAnc),
      lease.ltOwn (mvcc.api.mvccLeases E.γ) ans ∗
      ⌜ans.getLast? = some x ∧ (∀ id, id ∈ x.2.2 ↔ id ∈ L) ∧ x.2.1 ≤ uint.nat γr.raft.ai0 + A.length⌝ ∗
      (lease.ltOwn (mvcc.api.mvccLeases E.γ) ans -∗ srvLtAt E γr A L) := by
  unfold srvLtAt apply.ltAnc
  dsimp only
  simp only [h, ↓reduceIte, Bool.false_eq_true]
  iintro ⟨%ans, %x, H, %hx⟩
  iexists ans, x
  iframe H
  isplitr
  · ipureintro; exact hx
  iintro H
  iexists ans, x
  iframe H
  ipureintro; exact hx

open Iris.ProofMode in
/-- (B9; ledger Session 32) The server's raft prefix is empty (`srvKVInvs`'s). -/
theorem srvKVInvs_pre (E : apply.AEnv GF) (γr : ReadNames) : srvKVInvs (GF := GF) E γr ⊢ ⌜γr.raft.pre = []⌝ := by
  iintro #H
  iunfold srvKVInvs at H
  icases H with ⟨-, -, -, -, -, -, -, %h, -⟩
  ipureintro; exact h.2.1

open Iris.ProofMode in
/-- (B9; ledger Session 32) **The floor and LT's mark step at the next index** (`srvRestM_floor`'s, for
`applied_predepositM`): the applied log `A` through `i = a + 1`, committed; the apply thread's `¼` lent, T3′'s floor
at `i`, and the mark's step from `a` to `i`: in a cluster that grants leases, the anchors lent out of `srvLtAt`, the
last one's certificate (`ltCert_domAt`, the lessor's handle `ltPsiPin`) and its domain at `i`, which is `A`'s table
(`srvLtAt`'s live set; the committed prefix through `i` is `A`, `pre = []`). -/
theorem srvRestM_floorLt (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (a i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + A.length) (ha : uint.nat i = uint.nat a + 1)
    (hpre : γr.raft.pre = []) :
    ⊢ srvRestM (GF := GF) E γr A -∗ srvRLogLb γr.raft A -∗ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi γr) -∗
      |={⊤}=> dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) ∗ claimFloor γr i (srvClaimM γr A) ∗
        (ltMarkIf E γr a -∗ ltMarkIf E γr i ∗
          (dghostVar E.γcl (DFrac.own (1 : Qp).half.half) (srvClaimM γr A) -∗ srvRestM E γr A)) := by
  have hs : A.length < 2 ^ 64 := by
    have h2 : uint.Z γr.raft.ai0 ≥ 0 := by word
    have h3 : uint.Z i < 2 ^ 64 := by word
    omega
  have hin : uint.nat i = uint.nat γr.raft.ai0 + A.length := by word
  iintro HR #HA #Hpin
  cases hlg : E.lg
  · icases srvRestM_floor E γr A i hi $$ [HR HA] with ⟨Hq, #Hnf, HRw⟩
    · iframe HR HA
    imodintro
    iframe Hq Hnf
    iintro -
    iframe HRw
    rw [ltMarkIf_off E γr i hlg]
    itrivial
  iunfold srvRestM at HR
  icases HR with ⟨HB, Hch⟩
  ihave ⟨HAt, HU, HLa⟩ := (srvRestMB_eq_at E γr A).1 $$ HB
  icases srvLtAt_lend E γr A _ hlg $$ HLa with ⟨%ans, %x, Ho, %hx, HLw⟩
  obtain ⟨hlast, hxD, hxa⟩ := hx
  icases lease.ltOwn_facts _ ans $$ Ho with ⟨Ho, -, -, #Hcs⟩
  ihave #Hcx := BigSepL.bigSepL_mem (Φ := fun x => lease.ltCert (mvcc.api.mvccLeases E.γ) x)
    (List.mem_of_getLast? hlast) $$ Hcs
  ihave Hdx := ltCert_domAt _ γr x $$ [Hpin Hcx]
  · iframe Hpin Hcx
  icases Hdx with >#Hdx
  ihave #Hend : ltDomAt γr (uint.nat i) x.2.2 $$ []
  · iunfold ltDomAt
    imodintro
    iintro %P #HP %hP
    ihave %Hpf := srvRLogLb_prefix γr.raft P A $$ [$HP $HA]
    have hl : P.length = A.length := by omega
    have hPA : P = A := by
      rcases Hpf with h | h
      · exact h.eq_of_length hl
      · exact (h.eq_of_length hl.symm).symm
    subst hPA
    ipureintro
    intro id
    rw [hxD id, appliedTableM_true, hpre, List.nil_append]
  iunfold apply.claimHalf at Hch
  icases Hch with ⟨Hq, Hck, Hpk, Hok, Hle⟩
  imodintro
  iframe Hq
  isplitr
  · iapply claimFloor_of_log γr i (srvClaimM γr A) A hi hs (by unfold srvClaimM; exact Int.le_refl _) $$ HA
  iintro #Hm
  iapply ltMarkIf_lend E γr a i _
  iframe Hm
  rw [ltLendIf_on E γr a i _ hlg]
  iunfold ltLend
  iexists ans, x
  iframe Ho Hdx Hend
  isplitr
  · ipureintro; exact ⟨hlast, by omega, Or.inl ha⟩
  iintro Ho Hq
  iunfold srvRestM
  isplitl [HAt HU HLw Ho]
  · iapply (srvRestMB_eq_at E γr A).2
    iframe HAt HU
    iapply HLw $$ Ho
  iunfold apply.claimHalf
  iframe Hq Hck Hpk Hok Hle

open Iris.ProofMode in
/-- (#90 keepAliveOnce LT, B9; `/shared/tmp/lease-lt-design.md`, ledger Sessions 32, 33) **LT's law: the mark at least
at an applied index**: in a cluster that grants leases, the applied index's invariant and a lower bound `c` of the
applied index give LT's mark at an index `a ≥ c` (`appliedFloor`'s: at the ghost index, or one past it while
deposited). -/
theorem ltMark_of_applied (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (c : w64) (hlg : E.lg = true) :
    ⊢ srvAppliedInvM (GF := GF) s E γr -∗ appliedAtLeast γr c ={⊤}=∗
      ∃ a : w64, ⌜uint.Z c ≤ uint.Z a⌝ ∗ ltMark (mvcc.api.mvccLeases E.γ) γr a := by
  iintro #Hinv #Hc
  iunfold srvAppliedInvM at Hinv
  iinv Hinv with Hi Hclose
  iunfold srvAppliedBodyM at Hi
  icases Hi with ⟨%vat, %v0, %Lc, %M, %p, Hat, >Hauth, >HM, >Hp, >%HMk, >#HLc, >#HcL, >#Hkl, >Hfl⟩
  iunfold appliedAtLeast at Hc
  ihave %Hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Hauth Hc
  icases appliedFloor_mark E γr v0 p $$ Hfl with ⟨Hfl, %am, #Hm, %ham⟩
  imod Hclose $$ [Hat Hauth HM Hp Hfl] with -
  · inext
    iunfold srvAppliedBodyM
    iexists vat, v0, Lc, M, p
    iframe Hat Hauth HM Hp HLc HcL Hkl Hfl
    ipureintro; exact HMk
  imodintro
  iexists am
  isplitr
  · ipureintro
    have h1 := Hle.2
    have h2 : uint.Z am ≥ uint.Z v0 := by split at ham <;> omega
    word
  rw [← ltMarkIf_on E γr am hlg]
  iexact Hm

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


/-- **The apply thread's view of the server in the mode `on`** (`isServer` at `false`): the
fields with the wait in the mode (`srvFieldsAtM`) and the atomics in the mode (`srvAtomicsM`). -/
def isServerM (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF := fun _ => iprop(True))
    (NX : Prop := lease.leasesNoExpiry) :
    IProp GF :=
  iprop(⌜ρ.rd = γr⌝ ∗ isServerCI s γ ci γr.raft.raft.cl TRow.triv (srvLink γr.raft.raft ρ.lw) ∗
    srvLatePub ρ.lw γr E ∗ (∃ v : SrvFields, srvFieldsAtM s γ ci γr.raft.raft.cl TM E ρ v Pf NX) ∗
    srvAtomicsM s E γr ∗ srvGenAt s E ρ ∗ srvRaftNode s ρ.raft ∗
    -- (the backend-auth-split stage, 2026-11-02) `isServer`'s thread bound
    ⌜threadBound GF ≤ backend.rdPoolN⌝ ∗
    -- (no-mode N3 m5a) every server runs the auth applier (`NewServer.spec`'s `E.authMode = .on γa`)
    ⌜E.authMode.isOn = true⌝)

instance isServerM_persistent (s : Loc) (γ : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Pf : backend.Data → IProp GF) (NX : Prop) :
    Persistent (isServerM s γ ci TM E ρ γr Pf NX) := by
  unfold isServerM; infer_instance

open Iris.ProofMode in
/-- (#90 LT, Part 14) **The lessor's certificate handle** (`srvFieldsAtM_ltPin`; moved from `SnapApplyOpts`, ledger Session 32). -/
theorem isServerM_ltPin {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi ρ.rd) := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, #Hv, -⟩
  icases Hv with ⟨%v, #Hf⟩
  iapply srvFieldsAtM_ltPin
  iexact Hf

open Iris.ProofMode in
/-- (#90 LT, ledger Session 29) **`isServerM_ltPin` at the server's read names** (`isServerM`'s `ρ.rd = γr`). -/
theorem isServerM_ltPinR {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ lease.ltPsiPin (mvcc.api.mvccLeases E.γ) (ltPsi γr) := by
  iintro #H
  ihave #H2 := H
  iunfold isServerM at H2
  icases H2 with ⟨%h, -⟩
  subst h
  iapply isServerM_ltPin
  iexact H

/-- (no-mode N3 m5a) **A server runs with auth on.** -/
theorem isServerM_isOn {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ ⌜E.authMode.isOn = true⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, -, -, -, -, -, %h⟩
  ipureintro; exact h

/-- (no-mode N3 m5a) **No server runs with auth off**: an `isServerM` at a mode-off environment is
absurd (the `AuthC.off` arms). -/
theorem isServerM_off {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (P : IProp GF) (h : E.authMode.isOn = false) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ P := by
  iintro #H
  ihave %h' := isServerM_isOn s γ ci TM E ρ γr $$ H
  rw [h] at h'; cases h'

/-- **The current backend's open-token names are the protocol's** (`srvBeHooked_names`). -/
theorem isServerM_names {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ ∃ B : mvcc.KBReal,
      ⌜E.BkTie = srvBkTie B ∧ γ.ph.bopn = B.γB.opn ∧ γ.ph.bcls = B.γB.cls⌝ := by
  iintro #H
  iunfold isServerM at H
  icases H with ⟨-, -, -, ⟨%v, #Hf⟩, -⟩
  iunfold srvFieldsAtM at Hf
  icases Hf with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hbh, -⟩
  iapply srvBeHooked_names $$ Hbh

/-- (#90 pg64) **The server's minimum lease TTL is its KV names'** (`srvEnvOk`'s `srvLpFix.mt`). -/
theorem isServerM_mt {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ ⌜E.mt = γr.kv.lt.mt⌝ := by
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
theorem isServerM_termPos {NX : Prop} (hTP : srvTermPos_of_cluster.law (GF := GF)) (s : Loc) (γ : ApplyNames)
    (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ srvTermPos γr.raft.raft.cl := by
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
theorem isServerM_ciPair {NX : Prop} (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (L : List EntryModel) (m : EntryModel) :
    isServerM (GF := GF) s γ ci TM E ρ γr (NX := NX) ⊢ srvRLogLb γr.raft (L ++ [m]) -∗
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
    (st : auth.AuthState) : IProp GF :=
  iprop(∃ ua : GoInterface, srvUberApplyAddr s ↦ ua ∗ srvUberBase s ua E (srvApi.srvChan γA lw) ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗
    srvApplyKVW E (srvApi.srvChan γA lw) ua x ∗ srvBeOwn s E lw ∗ revAuth E x.log ∗ srvAuthApplyResB s E st ∗
    (∃ (w : GoInterface) (RD : IProp GF), srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) ∗ RD) ∗
    (∃ rd : GoFunc, lease.rdOwn (mvcc.api.mvccLeases E.γ) rd ∗ mvcc.api.mvccDeleter rd E.γ))

/-- **The apply thread's applier state in the mode `on`** (the auth-mode merge's step 1,
2026-10-29): `srvApplyKV` off (the auth state `st` unused), `srvApplyKVOn` on. -/
def srvApplyKVM (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) : IProp GF :=
  srvApplyKVOn s E γw γA lw x st


theorem srvApplyKVM_true (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (st : auth.AuthState) : srvApplyKVM (GF := GF) s E γw γA lw x st = srvApplyKVOn s E γw γA lw x st :=
  rfl

/-- **The KV model's applied state in the mode `on`** (step 1): `kvApplied` off (the start's auth
state `st₀` and the latest `st` unused), `kvAppliedOn` on, at the model's table (auth-lease S3a). -/
def kvAppliedM (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) (x : apply.ApplyKV) (st : auth.AuthState) : IProp GF :=
  kvAppliedOn γ γk A x st (kvLeases γk A)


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
    rw [← Hc, Hx.1, Hch, apply.alarmChain_authOn]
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
    rw [← Hc, Hx.1, Hch, apply.alarmChain_authOn]
  iframe Hakv
  iunfold kvRun
  iunfold kvApplied
  iframe Hka
  ipureintro; exact ⟨Hx, Hr⟩

end offlemma


end EtcdGrove
end Perennial
