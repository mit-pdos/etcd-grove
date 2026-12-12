/- Lean-first (no Rocq counterpart).

**The durability owner of a restart** (theorem A, v6 §2.1, the crash before registration; member-start lead,
2026-12-12; I-R, I-W). Today a restart's code holds raft's durable state (`realCodeR`: `raftState`, `nodeVacantA`) from
`walOpen` until `newRaftNode`'s `RestartNode` + `rnRestartAllocK.law`, and the allocation drops `token νk.tk`
(`rnRestartAllocK_law_holds`, `InvWalCrashSteps.lean`). The owner-held form:

* (a) the restart allocation keeping `token νk.tk` (`rnRestartAllocKT_law_holds`, the same proof);
* (b) the owner `durOwnR`: the invariant (with `raftState` inside its body from allocation), the invariant's crash
  token, the arm's node crash token, and the registration cell (the armed vacancy until the one-use registration);
* (c) registration (`durOwn_register`): the code's one-use token buys the vacancy, checked inside the owner;
* (d) one crash eliminator (`durOwn_crash`) that reads nothing of registration.

Defs tier; nothing imports it yet (ledger, 2026-12-12).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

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

/-- The registration cell's namespace (I-R; `durOwnR`'s cell). -/
def durOwnRegN : Namespace := nroot.@"durOwnReg"

/-- (b) **The durability owner** (I-R, I-W): the crash-aware durability invariant (raft's durable state inside
its body since allocation), its crash token, the arm's node crash token, and the registration cell at the code's
one-use token `γreg`: the armed vacancy until registration, then the token. Exclusive resources stay here; the code
gets `token γreg` and the persistent `rnDurInvK`. -/
def durOwnR (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (γreg : GName) : IProp GF :=
  letI := srvStor (GF := GF) γn
  iprop(rnDurInvK γn id νk h ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗
    inv durOwnRegN iprop(nodeVacantA γn.cl id νk.x ∨ token γreg))

/-- (I-R, I-W) The owner from the allocation (a) and raft's arm (`nodeVacant_arm` at `νk.x`): the code gets the one-use token. -/
theorem durOwn_alloc (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (E : CoPset) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ token νk.tk -∗ nodeVacantA γn.cl id νk.x -∗ nodeCrashTok γn.cl id νk.x ={E}=∗
      ∃ γreg : GName, durOwnR γn id νk h γreg ∗ token γreg := by
  iintro #Hinv Htk Hvac Hct
  imod (token_alloc (GF := GF)) with ⟨%γreg, Hreg⟩
  imod inv_alloc durOwnRegN E iprop(nodeVacantA γn.cl id νk.x ∨ token γreg) $$ [Hvac] with #Hc
  · inext; ileft; iexact Hvac
  imodintro
  iexists γreg
  iframe Hreg
  unfold durOwnR
  iframe Hinv Htk Hct Hc

/-- (c) (I-R) **Registration, once** (raft's `RestartNode` takes the vacancy): the code's token buys the armed vacancy; a
second registration is refuted inside the owner (the cell holds the token). -/
theorem durOwn_register (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (γreg : GName) (E : CoPset)
    (hE : ↑durOwnRegN ⊆ E) :
    letI := srvStor (GF := GF) γn;
    ⊢ durOwnR γn id νk h γreg -∗ token γreg ={E}=∗ durOwnR γn id νk h γreg ∗ ▷ nodeVacantA γn.cl id νk.x := by
  iintro Ho Hreg
  unfold durOwnR
  icases Ho with ⟨#Hinv, Htk, Hct, #Hc⟩
  imod inv_acc (E := E) hE $$ Hc with ⟨Hi, Hclose⟩
  icases Hi with (Hvac | >Hreg')
  · imod Hclose $$ [Hreg] with -
    · inext; iright; iexact Hreg
    imodintro
    iframe Hinv Htk Hct Hc Hvac
  · iexfalso
    iapply token_exclusive $$ Hreg Hreg'

/-- (d) **The one crash eliminator at the owner** (I-R, I-W): `rnDurK_crash.law` at the owner's tokens. It reads
nothing of the registration cell, so it is the same before registration (the code's
token unspent, the vacancy in the cell) and after it (the vacancy in raft's node, which `nodeCrash` returns either way,
`InvNodeRule`). -/
theorem durOwn_crash (hcrash : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (γreg : GName) (E : CoPset) (Φ : WalHist → StorContents → IProp GF)
    (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI := srvStor (GF := GF) γn;
    ⊢ durOwnR γn id νk h γreg -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗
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
  icases Ho with ⟨#Hinv, Htk, Hct, -⟩
  iapply (hcrash γn id νk h E Φ hE1 hE2) $$ Hinv Hcl Hlc Hcr Htk Hct Hcb

end

end Perennial.EtcdGrove
