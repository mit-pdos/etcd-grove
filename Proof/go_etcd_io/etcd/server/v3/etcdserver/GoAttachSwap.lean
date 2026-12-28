/-
**A `GoAttach` goroutine's level 0, lent for its level 1** (lease timing S5 stage B, #90, 2026-12-08;
ledger 2026-12-08, ruling (4) corrected). Lean-first.

`goAttachInv` (`InvGoAttach.lean`) counts the wait group's counter `d + q`: `d` started goroutines, each
backed by a deposited level-0 token (receipt `goRunning`), and `q` pending adds, each backed by a
deposited level-1 token (receipt `goPending`). A started goroutine that needs its own level 0 (the
revocation's inner goroutine: the lessor's pool and `Remaining()`, at level 0) and not its level 1
moves to the pending side for a while: it deposits its level 1 and takes a level 0 out
(`goAttach_lend0`), and back before its `Done` (`goAttach_return0`). The counter does not move, so
nothing of `GoAttach.spec`, `goAttachInv` or `srvGoAttachOk` changes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **A started goroutine lends its level 1 for its level 0**: its level-1 token deposited as a pending
add's, a deposited level-0 token taken out, its receipt `goRunning` turned into `goPending`. -/
theorem goAttach_lend0 (s : Loc) (γ : GoNames) :
    srvGoAttachOk (GF := GF) s γ ∗ goRunning γ ∗ levelTok 1 ⊢ |={⊤}=> goPending γ ∗ levelTok 0 := by
  iintro ⟨#Hok, Hrt, H1⟩
  iunfold srvGoAttachOk at Hok
  icases Hok with ⟨%ch, %c, -, -, -, #Hinv, -, -, -, -, -⟩
  iinv Hinv with Hi Hclose
  iunfold goAttachInv at Hi
  icases Hi with ⟨%b, %ctr, %k, %pq, %pa, %dq, >Hbi, >Hwgo, >Hk, >Hq, >Ha, >Hrun, >Hp, >Hat, >%Hc, >%Hdq, Hw⟩
  iunfold goRunning at Hrt
  icombine Hrun Hrt gives %Hle
  have Hdq1 : dq = DFrac.own 1 := by
    rcases Hdq with h | ⟨-, h, -, -, -⟩
    · exact h
    · omega
  subst Hdq1
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  icases (levelToks_add 0 k' 1).1 $$ Hk with ⟨Hk, H0⟩
  icases levelToks_add_one_lt 1 pq $$ [H1 Hq] with ⟨-, Hq⟩
  · iframe
  imod ownTokAuth_delete_S γ.run k' $$ Hrun Hrt with Hrun
  imod ownTokAuth_S γ.pend pq $$ Hp with ⟨Hp, Hptok⟩
  imod Hclose $$ [Hbi Hwgo Hk Hq Ha Hrun Hp Hat Hw] with -
  · inext
    iunfold goAttachInv
    iexists b, ctr, k', pq + 1, pa, DFrac.own 1
    iframe
    ipureintro
    exact ⟨⟨Hc.1, by omega⟩, Or.inl rfl⟩
  imodintro
  iframe H0
  iunfold goPending
  iexact Hptok

/-- **The lent level 1 back for the level 0**: `goAttach_lend0` undone, the receipt `goRunning` again
(for the goroutine's `Done`). -/
theorem goAttach_return0 (s : Loc) (γ : GoNames) :
    srvGoAttachOk (GF := GF) s γ ∗ goPending γ ∗ levelTok 0 ⊢ |={⊤}=> goRunning γ ∗ levelTok 1 := by
  iintro ⟨#Hok, Hpt, H0⟩
  iunfold srvGoAttachOk at Hok
  icases Hok with ⟨%ch, %c, -, -, -, #Hinv, -, -, -, -, -⟩
  iinv Hinv with Hi Hclose
  iunfold goAttachInv at Hi
  icases Hi with ⟨%b, %ctr, %k, %pq, %pa, %dq, >Hbi, >Hwgo, >Hk, >Hq, >Ha, >Hrun, >Hp, >Hat, >%Hc, >%Hdq, Hw⟩
  iunfold goPending at Hpt
  icombine Hp Hpt gives %Hle
  have Hdq1 : dq = DFrac.own 1 := by
    rcases Hdq with h | ⟨-, -, h, -, -⟩
    · exact h
    · omega
  subst Hdq1
  obtain ⟨q', rfl⟩ : ∃ q', pq = q' + 1 := ⟨pq - 1, by omega⟩
  icases (levelToks_add 1 q' 1).1 $$ Hq with ⟨Hq, H1⟩
  icases levelToks_add_one_lt 0 k $$ [H0 Hk] with ⟨-, Hk⟩
  · iframe
  imod ownTokAuth_delete_S γ.pend q' $$ Hp Hpt with Hp
  imod ownTokAuth_S γ.run k $$ Hrun with ⟨Hrun, Hrtok⟩
  imod Hclose $$ [Hbi Hwgo Hk Hq Ha Hrun Hp Hat Hw] with -
  · inext
    iunfold goAttachInv
    iexists b, ctr, k + 1, q', pa, DFrac.own 1
    iframe
    ipureintro
    exact ⟨⟨Hc.1, by omega⟩, Or.inl rfl⟩
  imodintro
  iframe H1
  iunfold goRunning
  iexact Hrtok

end lemmas

end EtcdGrove
end Perennial
