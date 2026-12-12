/- Lean-first (no Rocq counterpart).

**The durability owner of a restart** (theorem A, v6 §2.1, the crash before `newRaftNode`; member-start lead,
2026-12-12; I-R, I-W). Today a restart's code holds raft's durable state (`realCodeR`: `raftState`, `nodeVacantA`) from
`walOpen` until `newRaftNode`'s `RestartNode` + `rnRestartAllocK.law`, and the allocation drops `token νk.tk`
(`rnRestartAllocK_law_holds`, `InvWalCrashSteps.lean`). The owner-held form:

* (a) the restart allocation keeping `token νk.tk` (`rnRestartAllocKT_law_holds`, the same proof);
* (b) the owner `durOwnR`, one fact with no arms: the invariant (with `raftState` inside its body from allocation),
  the invariant's crash token and the arm's node crash token; the code holds the armed vacancy itself (coordinator's
  ruling 2026-12-12: no registration cell);
* (d) one crash eliminator (`durOwn_crash`) that reads nothing of the vacancy;
* (e) `RestartNode`'s read of raft's state served from the owner's invariant once the allocation precedes
  `newRaftNode` (`durOwn_restartAU`: `RestartNode.spec`'s client update at `⊤ \ srvClusterN`).

Defs tier; nothing imports it yet (ledger, 2026-12-12).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Spec.go_etcd_io.raft.v3.RestartNode

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (a) `rnRestartAllocK.law` keeping the invariant's crash token `token νk.tk` (I-R, I-W). -/
abbrev rnRestartAllocKT.law : Prop :=
  ∀ (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (S : RaftState) (l₀ : List LogEntry),
    ViewOkB ⟨S, σ.hs, none, l₀⟩ σ →
    ⊢ rnRestartWal γn.cl (γn.snapLoc id) h σ -∗ walSnapCert γn.cl σ -∗ walSnapDur sd σ -∗ isCommittedLogLb γn.cl l₀ -∗
      raftState γn.cl id S ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h⌝ ∗ rnDurInvK γn id νk h ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν l₀ ∗ token νk.tk

theorem rnRestartAllocKT_law_holds : rnRestartAllocKT.law (GF := GF) := by
  intro γn id x sd h σ S l₀ hv
  iintro Hw #Hc #Hd #Hl HrS
  iunfold rnRestartWal at Hw
  icases Hw with ⟨%Hs, Hr, #Hsy, %Hp, #Hdg⟩
  obtain ⟨hidx, hrd0, hcl, hcm, hnd⟩ := Hp
  have hrd : HistReads σ Hs := histReads_of_noDangling hrd0 hcl hnd
  have hok : HistOkK ((⟨S, σ.hs, none, l₀⟩ : WalView), none) Hs Hs.length :=
    histOk_restart hrd0 hcl hidx hcm hv.1.1
  ihave #Hhc := walHistCertsK_alloc γn.cl (γn.snapLoc id) sd Hs σ hrd $$ [Hc Hd Hdg]
  · iframe Hc Hd Hdg
  imod rnDurK_allocF γn id x sd h σ Hs Hs.length ⟨S, σ.hs, none, l₀⟩ false (fun h => by cases h) hv.1 hv.2 rfl
    hv.1.2.2.2.2.1 hok hrd $$ Hr Hc Hsy Hhc Hl HrS with ⟨%νk, %Hx, #Hinv, Hv, Hst, Hap, #Hlb, Htk⟩
  ihave #Hinv' := Hinv
  iunfold rnDurInvK at Hinv'
  icases Hinv' with ⟨%Hh, -⟩
  imodintro
  iexists νk
  iframe Hinv Hv Hst Hap Hlb Htk
  ipureintro; exact ⟨Hx.1, Hx.2, Hh⟩

/-- (b) **The durability owner** (I-R, I-W; ledger 2026-12-12, (d) as amended: one fact, no arms): the crash-aware
durability invariant (raft's durable state inside its body since allocation), its crash token, and the arm's node
crash token. Exclusive crash rights stay here; the code gets the persistent `rnDurInvK` and the armed vacancy
`nodeVacantA` itself (a one-use right whose uniqueness is raft's own, and which the crash never needs back: raft's
`nodeCrash` returns the vacancy whether a node of the arm ran or not, `InvNodeRule`). -/
def durOwnR (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) : IProp GF :=
  letI := srvStor (GF := GF) γn
  iprop(rnDurInvK γn id νk h ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x)

/-- (I-R, I-W) The owner from the allocation (a) and raft's arm's crash token (`nodeVacant_arm` at `νk.x`). -/
theorem durOwn_alloc (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ token νk.tk -∗ nodeCrashTok γn.cl id νk.x -∗ durOwnR γn id νk h := by
  iintro #Hinv Htk Hct
  unfold durOwnR
  iframe Hinv Htk Hct

/-- (d) **The one crash eliminator at the owner** (I-R, I-W): `rnDurK_crash.law` at the owner's tokens. It reads
nothing of the vacancy, so it is the same whether `RestartNode` has taken it or not (raft's `nodeCrash` returns it
either way, `InvNodeRule`). -/
theorem durOwn_crash (hcrash : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (E : CoPset) (Φ : WalHist → StorContents → IProp GF)
    (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI := srvStor (GF := GF) γn;
    ⊢ durOwnR γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗
      (∀ (Hs : WalHist) (n : Nat), ⌜n = 0 → snapLone Hs⌝ -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) ={E \ ↑rnDurKN}=∗
          walHistH h Hs true ∗
          ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
            ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
                walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j)⌝ -∗
              Φ (Hs.take j) σ) ={E}=∗
      (∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist), Φ Hc σ ∗
        raftState γn.cl id S ∗ nodeVacant γn.cl id ∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ ∗
        walSnapCert γn.cl σ ∗ walSnapDur νk.sd σ ∗ walDanglingValid γn.cl (γn.snapLoc id) Hc ∗
        isCommittedLogLb γn.cl l) ∨
      rnTakenK νk := by
  iintro Ho #Hcl Hlc Hcr Hcb
  unfold durOwnR
  icases Ho with ⟨#Hinv, Htk, Hct⟩
  iapply (hcrash γn id νk h E Φ hE1 hE2) $$ Hinv Hcl Hlc Hcr Htk Hct Hcb

/-- (I-R, I-W) The durability invariant's namespace lies outside the cluster's (`RestartNode`'s update mask). -/
theorem rnDurKN_srvClusterN : (↑rnDurKN : CoPset) ⊆ ⊤ \ ↑srvClusterN := fun x hx =>
  Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hc =>
    (Iris.Std.LawfulSet.mem_diff.1 (srvClusterN_rnDurKN x hc)).2 hx⟩

/-- (e) (I-R, I-W) **`RestartNode`'s update served by the durability invariant**: the code's half of the view at `vk`
(after the allocation, `rnWalViewKF νk vk f`) and `notCrashed` give `RestartNode.spec`'s client update at the
records `σ` holding `durOf vk`, with `Q S := rnWalViewKF νk vk f ∗ ⌜S = durOf vk⌝`: the invariant opened at
`⊤ \ srvClusterN`, its crashed arm refuted by `notCrashed`, its taken arm by the code's `token νk.ν.ok`, `S` pinned by
the view's halves. No later credit (an AU's abort hands its frame back, so a credit spent inside could not be
returned). -/
theorem durOwn_restartAU (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (vk : WalViewK) (f : Bool)
    (σ : StorContents) (hS : StorageHolds (durOf vk) σ) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewKF νk vk f -∗ notCrashed -∗
      AU <{ ∃∃ (S : RaftState), ▷ raftState γn.cl id S ∗ ⌜StorageHolds S σ⌝ }> @ ⊤ \ ↑srvClusterN, ∅
         <{ raftState γn.cl id S, COMM notCrashed ∗ (rnWalViewKF νk vk f ∗ ⌜S = durOf vk⌝) }> := by
  letI := srvStor (GF := GF) γn
  haveI : Inhabited WalViewK := ⟨vk⟩
  haveI : Inhabited StorContents := ⟨σ⟩
  iintro #Hinv Hvw Hnc
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨Hv, Hok⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv⟩
  iauintro
  unfold atomic_acc
  imod inv_acc rnDurKN_srvClusterN $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with (Hb | ⟨Hs', Ha', Hok', Htn'⟩)
  rotate_left
  · imod Hok' with Hok'
    iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk', %σ', %Hs, %n, %fv, Hv0, Hcm, Htn, Hr, Hhh, Hsc, Hsy, Hhc, Hlb, Hbr, Hp, Hraft, Hslot⟩
  imod Hv0 with Hv0
  icombine Hv Hv0 gives %Hag
  have Hvv : (vk, f) = (vk', fv) := Hag.2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj Hvv
  icases Hraft with (⟨HrS, Hpend⟩ | ⟨Hcr, Htk⟩)
  rotate_left
  · imod Hcr with Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hmc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iexists (durOf vk)
  isplitl [HrS]
  · isplitl [HrS]
    · iexact HrS
    · ipureintro; exact hS
  isplit
  · iintro ⟨HrS, -⟩
    imod Hmc with -
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hp HrS Hpend Hslot] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists vk, σ', Hs, n, f
      iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hp Hslot
      ileft; iframe HrS Hpend
    imodintro
    iframe Hnc Hv Hok
  · iintro HrS
    imod Hmc with -
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hp HrS Hpend Hslot] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists vk, σ', Hs, n, f
      iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hp Hslot
      ileft; iframe HrS Hpend
    imodintro
    iframe Hnc
    isplitl [Hv Hok]
    · iunfold rnWalViewKF; iframe Hv Hok
    · ipureintro; rfl
end

end Perennial.EtcdGrove
