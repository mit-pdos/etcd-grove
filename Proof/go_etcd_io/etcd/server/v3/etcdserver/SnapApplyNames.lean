/-
**The names after `applySnapshot`** (D22 receiver epochs, S8d, 2026-10-26; step 1 of
`srvSnapApplied_of_walk`, `notes/snapshot-s8-plan.md`, "S8d, where it stopped"): the protocol's
names `γ'` at the snapshot's backend, its batch lock's meta resource `TM'`, the apply thread's state
`st'` after `ci.SetBackend`'s load, and the environment `E'` on the new backend, with the facts the
post's assembly and its step lemmas (`SnapApply{IsServer,Opts,KV,Rest,Closer}.lean`) read off them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApplyDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-- **The protocol's names at the snapshot's backend** `γB` (`snapWalkPost`'s
`γ.withPh (futPhys π0 γB)`). -/
abbrev snapγ (γ : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) : ApplyNames :=
  γ.withPh (futPhys π0 γB)

/-- **The apply thread's state after the swap** (`snapWalkPost`'s `applyThread`): loaded at the
snapshot's index `i`, everything through `i` processed, nothing in flight. -/
abbrev snapSt (γ' : ApplyNames) (i : w64) : ApplyState :=
  stLoaded γ' { k := W64 0, p := i, eff := i, pending := false }

theorem snapSt_k (γ : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (i t : w64)
    (hm : π0.m0 = (i, t)) : (snapSt (snapγ γ π0 γB) i).k = i := by
  have h0 : (snapγ γ π0 γB).m0 = π0.m0 := rfl
  unfold snapSt stLoaded; simp only [↓reduceIte, h0, hm]

theorem snapSt_pending (γ' : ApplyNames) (i : w64) : (snapSt γ' i).pending = false := by
  unfold snapSt stLoaded; split <;> rfl

/-- The consistent index after the swap is the snapshot's (`srvSnapApplied`'s `ciEff`). -/
theorem snapSt_ciEff (γ : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (i t : w64)
    (hm : π0.m0 = (i, t)) : ciEff (snapγ γ π0 γB) (snapSt (snapγ γ π0 γB) i).k = i := by
  have h0 : (snapγ γ π0 γB).m0 = π0.m0 := rfl
  rw [snapSt_k γ π0 γB i t hm]; unfold ciEff; split
  · rename_i h; subst h; rw [h0, hm]
  · rfl

/-- `srvSnapApplied`'s `loopOk` at the snapshot's index. -/
theorem snapSt_loopOk (γ : ApplyNames) (π0 : ApplyPhys) (γB : backend.BNames) (i t : w64)
    (hm : π0.m0 = (i, t)) : loopOkL (snapγ γ π0 γB) (snapSt (snapγ γ π0 γB) i) i := by
  refine ⟨snapSt_pending _ i, ?_, by unfold snapSt stLoaded; split <;> simp_all⟩
  rw [snapSt_ciEff γ π0 γB i t hm]
  have : (snapSt (snapγ γ π0 γB) i).p = i := by unfold snapSt stLoaded; split <;> rfl
  rw [this]; omega

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The apply environment on the snapshot's backend** (`AEnv.onBe`): the backend tie at the new
backend `d'`, the batch lock's invariant at the new names `γ'` with the meta resource `TM'`, the new
post-lock hook `g`, the consistent index's resources at `γ'`, and the rest buckets' resource and
write right of the new backend `γB` with the server's objects on its real backend `be`
(`srvObjsOn`; (I-R; D67 lead 21) the write right unissued, `False`, as `srvEnvOk`). (Strict M1, 2026-11-06: the store is restored in place, its handle and names `E.γ`
kept; until then the store's names at the restored physical names `p'`.) (B3, 2026-12-06) The new backend's
lend token's name `γL`, fresh at `Restore` (d6 §13.12.1, G2). (I-L; D67 lead 27, codex-1 #92 7687128068) The new
backend's contract predicate `Pr` (`PrB`), rebound at the swap, not inherited: `True` on the uninstalled path. -/
def snapE (E : apply.AEnv GF) (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (ci : Loc)
    (d' : mvcc.KBReal) (g : GoFunc) (γB : backend.BNames) (al ast lp cl be : Loc) (U : w64 → Option (List GoString))
    (γL : GName) (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (secured : Bool := false) : apply.AEnv GF :=
  E.onBe (srvBkTie d') (fun _ => batchLockInv γ' TM') g (srvCiC γ' ci)
    (srvRestOwnAtH secured E.authMode γB cl (srvObjsOn al ast lp cl be U)) iprop(False) γL
    γ'.ph.ck d'.γB.okf (fun _ => Pr)

section snapE
variable (E : apply.AEnv GF) (γ' : ApplyNames) (TM' : MetaCI → IProp GF) (ci : Loc)
  (d' : mvcc.KBReal) (g : GoFunc) (γB : backend.BNames) (al ast lp cl be : Loc) (U : w64 → Option (List GoString))
  (γL : GName) (Pr : GMap GoString backend.BktData → IProp GF) {secured : Bool}

@[simp] theorem snapE_kv : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).kv = E.kv := rfl
@[simp] theorem snapE_γ : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γ = E.γ := rfl
@[simp] theorem snapE_γs : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γs = E.γs := rfl
@[simp] theorem snapE_Nx : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).Nx = E.Nx := rfl
@[simp] theorem snapE_Cp : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).Cp = E.Cp := rfl
@[simp] theorem snapE_win : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).win = E.win := rfl
@[simp] theorem snapE_Wt : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).Wt = E.Wt := rfl
@[simp] theorem snapE_stq : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).stq = E.stq := rfl
@[simp] theorem snapE_NxT : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).NxT = E.NxT := rfl
@[simp] theorem snapE_Pk :
    (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).Pk = fun _ => batchLockInv γ' TM' := rfl
@[simp] theorem snapE_BkTie :
    (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).BkTie = srvBkTie d' := rfl
@[simp] theorem snapE_f : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).f = g := rfl
@[simp] theorem snapE_RD : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).RD = E.RD := rfl
@[simp] theorem snapE_adminGate :
    (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).adminGate = E.adminGate := rfl
@[simp] theorem snapE_γrev : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γrev = E.γrev := rfl
@[simp] theorem snapE_authMode :
    (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).authMode = E.authMode := rfl
@[simp] theorem snapE_authOn :
    (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).authOn = E.authOn := rfl
@[simp] theorem snapE_FS : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).FS = E.FS := rfl
@[simp] theorem snapE_ciC : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).ciC = srvCiC γ' ci := rfl
@[simp] theorem snapE_RO : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).RO =
    srvRestOwnAtH secured E.authMode γB cl (srvObjsOn al ast lp cl be U) := rfl
@[simp] theorem snapE_RW : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).RW = iprop(False) := rfl
@[simp] theorem snapE_lg : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).lg = E.lg := rfl
@[simp] theorem snapE_lm : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).lm = E.lm := rfl
@[simp] theorem snapE_γbe : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γbe = E.γbe := rfl
@[simp] theorem snapE_γlv : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γlv = E.γlv := rfl
@[simp] theorem snapE_cret : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).cret = E.cret := rfl
@[simp] theorem snapE_γl : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).γl = γL := rfl
/-- (I-L; D67 lead 27) The new backend's contract predicate, rebound at the swap. -/
@[simp] theorem snapE_PrB : (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured).PrB = fun _ => Pr := rfl

/-- **The step `applySnapshot` makes** is a `beSucc` (`srvSnapApplied`'s). -/
theorem snapE_beSucc (γ : ApplyNames) (π0 : ApplyPhys) :
    beSucc γ E (snapγ γ π0 γB) (snapE E (snapγ γ π0 γB) TM' ci d' g γB al ast lp cl be U γL Pr secured) :=
  ⟨rfl, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-! What the server's view reads of the environment is its logical names', kept (`isServer`'s
parts; step 2). -/

theorem waitInv_snapE (w : GoInterface) (ρ : ReqNames) :
    waitInv w ρ (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) = waitInv w ρ E := rfl

/-- The server's KV invariants and atomics are the logical names' (strict M1: the store restored in
place). -/
theorem srvAtomics_snapE (s : Loc) (γr : ReadNames) :
    srvAtomics (GF := GF) s (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) γr = srvAtomics s E γr := rfl

/-- **The server's atomics in the mode, at the snapshot's environment** (P6.2, 2026-11-03): off,
`srvAtomics_snapE`; on, the KV invariants' tie to the store's history reads only the mode. (The mvcc
merge, 2026-11-06: the store restored in place, so the environment's KV parts are the old ones; until
then an entailment over the restored physical names `p'` and the compaction permit's names,
`mvcc.crevPermIs_cperm`.) -/
theorem srvAtomicsM_snapE (on : Bool) (s : Loc) (γr : ReadNames) :
    srvAtomicsM (GF := GF) s (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) γr =
      srvAtomicsM s E γr := by
  cases on <;> rfl

theorem srvGenAt_snapE (s : Loc) (ρ : ReqNames) :
    srvGenAt s (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) ρ = srvGenAt s E ρ := rfl

/-- The revisions' authority is of the logical names (step 4). -/
theorem revAuth_snapE (log : mvcc.Log) :
    revAuth (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) log = revAuth E log := rfl

/-- The write budget is of `γbe` (step 7). -/
theorem srvWTPool_snapE (γp : WTNames) :
    srvWTPool (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) γp = srvWTPool E γp := rfl

/-- A backend swap preserves the writer gate. On the untagged path the old
domain is available whenever the new generation requires it. -/
theorem domainGateAt_cast (E F : apply.AEnv GF) (L : List w64)
    (ht : F.rawTag = E.rawTag) (hγ : F.γ = E.γ) (hr : apply.rawDomain F → apply.rawDomain E) :
    apply.domainGateAt E L ⊢ apply.domainGateAt F L := by
  unfold apply.domainGateAt
  rw [ht]
  cases E.rawTag with
  | none =>
    unfold apply.domainGate
    rw [hγ]
    iintro H %h; iapply H; ipureintro; exact hr h
  | some p => iintro H; iexact H

/-- The lease resources survive a backend swap that preserves the domain update protocol. -/
theorem leasesLive_snapE (st : List EtcdKv)
    (hPr : Pr = (fun _ => iprop(True)) ↔ E.PrB = (fun _ _ => iprop(True))) :
    apply.leasesLive (GF := GF) (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) st =
      apply.leasesLive E st := by
  have h : apply.rawDomain (snapE E γ' TM' ci d' g γB al ast lp cl be U γL Pr secured) =
      apply.rawDomain E := by
    apply propext
    change (E.lpRow = none ∨ (fun _ : mvcc.KBReal => Pr) = (fun _ _ => iprop(True))) ↔ _
    unfold apply.rawDomain
    apply or_congr Iff.rfl
    refine Iff.trans ?_ hPr
    exact ⟨fun h => congrFun h d', fun h => by rw [h]⟩
  simp only [apply.leasesLive, apply.liveHalf, apply.domainGateAt, apply.domainGate, h]
  rfl

end snapE

end defs

end EtcdGrove
end Perennial
