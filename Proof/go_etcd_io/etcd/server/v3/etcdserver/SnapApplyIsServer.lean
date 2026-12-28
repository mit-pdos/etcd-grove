/-
**The server's view after `applySnapshot`** (D22 receiver epochs, S8d, step 2 of
`srvSnapApplied_of_walk`, `notes/snapshot-s8-plan.md`): `isServer` at the snapshot's names.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyNames

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **Step 2: `isServer` at the snapshot's names** `γ' = snapγ γ π0 d'.γB`, `TM' = metaTM d'.γB P`,
`E' = snapE …` (persistent, from the old view and the walk's `HCI'` and hook). (Strict M1,
2026-11-06: the store restored in place, so its KV invariants are the old ones, `srvAtomics_snapE`
by `rfl`; the new backend at the store's write invariant `mvccW d'.gx`, the batch lock's invariant
the epoch's `E'.Pk`; until then the store's names at the restored physical names and the mode
law.) (The mvcc merge, 2026-11-06: in the server's auth mode `on`, `isServerM`, as `lean`'s P6.2.) -/
theorem snap_isServer {γL : GName} (on : Bool) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (π0 : ApplyPhys) (P : backend.BParams)
    (d' : mvcc.KBReal) (g : GoFunc) (al ast lp cl : Loc) (hP : d'.P = P) (hbP : π0.bP = P) (hgnn : g ≠ func.nil)
    (hcK : ciKeys d'.P) (hhP : storage.hooksParams d'.P) (hmb : d'.P.has mvcc.membersBI) (hlp : mvcc.leaseParams P) (hk : Loc)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrOld : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (PrNew : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14; ledger "Amendment D1 specSnapM") the server's CI pair predicate, hook predicate, the old and the
    -- new generation's batch-lock data families (defaults `srvCIP`, `hookSpec`, `metaTMR`)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMo : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    (TMn : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl)
    -- (ledger "Amendment D1 held family, layer 2") the old and the new generation's held families
    (TMoh : ApplyNames → TMFam GF := fun _ => TMo) (TMnh : ApplyNames → TMFam GF := fun _ => TMn)
    -- A swap preserves whether the backend allows unrestricted writes.
    (hPr : PrNew = (fun _ => iprop(True)) ↔ PrOld = (fun _ => iprop(True)) := by rfl)
    (secured : Bool := false) (hsec : PrNew = (fun _ => iprop(True)) → secured = false := by intro; rfl) :
    isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrOld) (CIP := CIP) (HkS := HkS) (TMs := TMo) (TMh := TMoh) ∗
      srvClusterAddr s ↦□ cl ∗
      isServerCI s (snapγ γ π0 d'.γB) ci γr.raft.raft.cl TRow.triv Lk CIP ∗ HkS (snapγ γ π0 d'.γB) ci γr.raft.raft.cl (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ρ.lw #g ∗
      -- (2026-11-02, branch `snap-window`) the new backend's hooks, the server's `s.beHooks`
      srvLessorAddr s ↦□ lease.lessorIface lp ∗ srvAlarmStoreAddr s ↦□ al ∗
      lease.lessorInv lp (mvcc.api.mvccLeases E.γ) ∗ lease.lessorCfg lp ∗
      lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt ∗
      backend.hooksAt d'.be (storage.hooksIface hk) ∗ structFieldRef EtcdServer go!"beHooks" s ↦□ hk ∗
      srvRevokeReg (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
        ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) d' ∗
      -- (D11 (b) layer 2) at its hooks' held resources (`srvBeHooked`'s)
      srvHookLock (snapγ γ π0 d'.γB) d'.γB d'.P (mvcc.api.mvccW d'.gx)
        (batchLockInv (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) d'.be PrNew
        (batchLockInv (snapγ γ π0 d'.γB)
          (TMnh (snapγ γ π0 d'.γB) (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))) ⊢
    isServerM s (snapγ γ π0 d'.γB) ci (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True)))
      (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) ρ γr (Lk := Lk) (PrW := PrNew) (CIP := CIP) (HkS := HkS) (TMs := TMn)
      (TMh := TMnh) := by
  subst hP
  unfold isServerM srvFieldsAtM
  iintro ⟨⟨%Hrd, #Hci, #Hlp, Hv, #Hat, #Hgen, #Hrn, %Htb, %Hon, -⟩, #Hcl, #Hci', #Hhook,
    #Hlpf, #Half, #Hlinv, #Hlcfg, #Hlmt, #HhkAt, #HbhF, #Hrr, #Hlock⟩
  icases Hv with ⟨%v, Hf⟩
  icases Hf with ⟨#Hlg, #Hlgn, #Hw, #Hwi, %HP, %Henv, #Hhk, #Hles, #Hlok, #Hfc, #Hal,
    #Hclv, #Hrc, #Hq, #Hlm, #Hmid, #Hli, #He, #Ht, #Hn, #Has, #Hbeh, #Hlcl⟩
  -- (2026-11-02) the new backend with the server's hooks: the old one's hooks are `s.beHooks`
  ihave %hPrOld := srvBeHooked_prB $$ Hbeh
  iunfold srvBeHooked at Hbeh
  icases Hbeh with ⟨%d0, %bh, %lgh, %gx0, -, #HbhF0, #Hbh, -, -⟩
  icombine HbhF HbhF0 gives %Hbh0
  subst Hbh0
  ihave #Hbeh' : srvBeHooked s (snapγ γ π0 d'.γB) ci γr.raft.raft.cl
      (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d'.P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp cl d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) (PrW := PrNew) (TMs := TMn) (TMh := TMnh) $$ []
  · iunfold srvBeHooked
    iexists d', hk, lgh, d'.gx
    iframe HbhF Hbh HhkAt Hlock
    isplitr
    · ipureintro
      exact ⟨rfl, hcK, hhP, rfl, rfl, rfl, rfl, rfl, rfl, hbP, rfl⟩
    · iintro !> %D -
      inext
      itrivial
  icombine Hcl Hclv gives %Heq
  subst Heq
  -- (the claim tie's ghost) the lease-primary resource's form, kept (`onBe` keeps `LR`, `γcl`, `γbe`, `γlv`)
  have hfix : srvLpFix s ρ.kv E := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := Henv; exact h
  have hgate : ((fun _ : mvcc.KBReal => PrNew) = (fun _ _ => iprop(True)) →
      E.lpRow = none ∧ (ρ.kv.au = true → γ.rd = false ∧ E.adminGate)) ∧
      (E.adminGate → (fun _ : mvcc.KBReal => PrNew) = (fun _ _ => iprop(True))) := by
    obtain ⟨⟨hopen, -⟩, hwrite⟩ := Henv.2.2.1.2.2.2
    constructor
    · intro h
      apply hopen
      rw [hPrOld, hPr.mp (congrFun h d')]
    · intro hg
      have ht := congrFun (hPrOld.symm.trans (hwrite hg)) d'
      rw [hPr.mpr ht]
  have hok : srvEnvOk s ρ.kv (snapγ γ π0 d'.γB) ci
      (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d'.P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp v.cluster d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) v.cluster
      ρ.raft.raft ρ.lw :=
    ⟨Henv.1, rfl, ⟨Henv.2.2.1.1, Henv.2.2.1.2.1, srvEnvOk_nxT (E := E) Henv, ⟨⟨hgate.1, Henv.2.2.1.2.2.2.1.2⟩, hgate.2⟩⟩,
      d'.γB, _, ⟨secured, rfl, fun h => hsec (congrFun h d')⟩, rfl, d', al, ast, lp, rfl, rfl, by rw [ReqNames.raft, Hrd], hmb, hfix⟩
  rw [srvAtomicsM_snapE (on := true), srvGenAt_snapE]
  isplitr
  · ipureintro; exact Hrd
  isplitr
  · iexact Hci'
  isplitr
  · iunfold srvLatePub; simp only [snapE_γs]; iunfold srvLatePub at Hlp; iexact Hlp
  isplitr
  · iexists { v with hook := #g }
    simp only
    rw [show waitInvM v.w ρ (snapE E (snapγ γ π0 d'.γB) (TMn (futPhys π0 d'.γB) d'.γB d'.P iprop(True) (fun _ => iprop(True))) ci d' g d'.γB al ast lp
      v.cluster d'.be (membership.memUrls (memBoot γr.raft.raft.boot)) γL PrNew secured) = waitInvM v.w ρ E from rfl]
    -- (the lease-expiry plan's X4) `lessorOk` at the environment's flag and the deployment's auth setting, unchanged
    rw [snapE_lg]
    iframe #
    isplitr
    · ipureintro
      exact ⟨rfl, rfl, hgnn⟩
    isplitr
    · ipureintro; exact hok
    iExactEq Hlcl; rfl
  iframe #
  isplitr
  · ipureintro; exact Htb
  isplitr
  · ipureintro; exact Hon
  iunfold srvLeaseSite
  iexists d', al, ast, lp, v.cluster, (membership.memUrls (memBoot γr.raft.raft.boot))
  isplitr
  · ipureintro; exact ⟨rfl, hlp, secured, rfl, fun h => hsec (congrFun h d')⟩
  simp only [snapE_γ, snapE, apply.AEnv.onBe]
  rw [srvLpFix.mt hfix]
  iframe Half Hlpf Hlinv Hlcfg Hlmt
  iintro !> _
  iExactEq Hrr; rfl

end proof
end EtcdGrove
end Perennial
