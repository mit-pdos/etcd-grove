/- Lean-first (no Rocq counterpart).

# S0's provider of `brSlotAcc` (#92 (C), route (ii); E OK #92 7615988469)

The run's keep slot `s0SrvK` provides the restart's accessor `brSlotAcc` (`BtRSlotAcc.lean`) at the stage
`s0Br γs st`: code's half of the slot's phase at `.image S` and its half of arm (ii)'s WAL stage (`s0BrN`, E's Q2: a
name of its own). The phase half refutes the fresh arms (a persistent accessor cannot hold it), the stage half picks
arm (ii)'s WAL side (`compArmIIAt`). At `.closed` code's restart writer `s0SW` is exactly `s0Br γs .closed`
(its image disjunct). Each law opens the slot (`s0_openII`), moves the arm and closes it with the slot's own
credit (the arm's parts it reads now are timeless; the rest is put back under the later).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLendFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtRSlotAcc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompBootFixR

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (WalAbs DataCl walHdlQ walHdlS walHdlP walHdlCur walOkFrom walHdl_SS walHdl_PS)

section s0br

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- (#92 (C)) **Code's stage of arm (ii)'s WAL side** at the slot's token name `γs`: its half of the phase at some
`.image S` and its half of the stage ghost. -/
def s0Br (γs : GName) (st : BrSt) : IProp etcdDistGF :=
  iprop(∃ S : RaftState, ghostVar (s0PhN γs) (1 : Qp).half (S0Ph.image S) ∗ ghostVar (s0BrN γs) (1 : Qp).half st)

/-- Code's restart writer is its stage at `.closed`. -/
theorem s0SW_image_br (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (γs : GName) (S : RaftState) :
    ghostVar (GF := etcdDistGF) (s0PhN γs) (1 : Qp).half (S0Ph.image S) ∗
      ghostVar (s0BrN γs) (1 : Qp).half BrSt.closed ⊢ s0Br γs BrSt.closed := by
  iintro ⟨Hp, Hb⟩
  unfold s0Br
  iexists S
  iframe Hp Hb

/-- **The slot opened at arm (ii)** (code's stage refutes the other contents): raft's state `S` the phase names,
both halves of the phase and of the stage (they agree), raft's state and the arm's WAL side under the later, and the
closing: at any raft state `S'` and stage `st'` (the slot's halves, raft's state, the WAL side), the slot closed with
its own credit. -/
theorem s0_openII (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (st : BrSt) (E : CoPset)
    (hE : (↑s0SlotN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ s0Br n.γs st -∗ notCrashed (hC := L.goose_crashGS) ={E, E \ ↑s0SlotN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ∃ S : RaftState,
        ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗ ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S) ∗
        ghostVar (s0BrN n.γs) (1 : Qp).half st ∗ ghostVar (s0BrN n.γs) (1 : Qp).half st ∗
        ▷ raftState C.γ.cl id S ∗ ▷ compArmIIAt C id n S st ∗
        (∀ (S' : RaftState) (st' : BrSt), ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S') -∗
          ghostVar (s0BrN n.γs) (1 : Qp).half st' -∗ ▷ raftState C.γ.cl id S' -∗ ▷ compArmIIAt C id n S' st' ={E \ ↑s0SlotN, E}=∗
          emp) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl Hbr Hnc
  unfold s0Br
  icases Hbr with ⟨%S, Hph, Hb⟩
  unfold s0SrvK
  imod inv_acc hE $$ Hsl with ⟨Hs, Hcls⟩
  icases Hs with (⟨>Hlc, Hs⟩ | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  unfold s0Body
  icases later_or.1 $$ Hs with (Hs | Hs)
  · imod later_exists_except0 $$ Hs with ⟨%x, Hs⟩
    icases Hs with ⟨>Hp, -⟩
    icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
    cases he
  icases Hs with ⟨>Hc, Hs⟩
  imod later_exists_except0 $$ Hs with ⟨%ph, Hs⟩
  icases Hs with ⟨>Hp, Ha⟩
  icases ghostVar_agree (s0PhN n.γs) _ _ _ _ $$ Hph Hp with %he
  subst he
  unfold s0ArmAt s0Arm2At
  icases Ha with ⟨Ha, Hsv⟩
  imod later_exists_except0 $$ Ha with ⟨%x, Ha⟩
  imod later_exists_except0 $$ Ha with ⟨%st0, Ha⟩
  icases Ha with ⟨#Hm, HrS, Htk, >Hb0, Hw, Hrl⟩
  icases ghostVar_agree (s0BrN n.γs) _ _ _ _ $$ Hb Hb0 with %hst
  subst hst
  imodintro
  iframe Hnc
  iexists S
  iframe Hph Hp Hb Hb0 HrS Hw
  iintro %S' %st' Hp1 Hb1 HrS1 Hw1
  imod Hcls $$ [Hlc Hc Hp1 Hm Htk Hrl Hsv Hb1 HrS1 Hw1] with -
  · inext
    ileft
    iframe Hlc
    iright
    iframe Hc
    iexists S0Ph.image S'
    iframe Hp1
    try dsimp only [s0ArmAt, s0Arm2At]
    iframe Hsv
    iexists x, st'
    iframe Hm HrS1 Htk Hb1 Hw1 Hrl
  imodintro
  iempintro

/-- The restart history's invariant allocated at a history `Hs0` read as `σ0`, whose tie is given (later). -/
theorem s0_brHAlloc (cl : Cluster) (S : RaftState) (h : WalH etcdDistGF) (Hs0 : WalHist) (σ0 : StorContents)
    (L : GooseLocalGS etcdDistGF) (E : CoPset) (hσ : walRead Hs0 = some σ0) (hok : walOkFrom Hs0.length Hs0) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ walHistH h Hs0 true -∗ brSyncedLb h Hs0.length -∗
      ▷ (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) ={E}=∗
      ∃ γH γtk : GName, brHInv cl S h γH γtk ∗ token (GF := etcdDistGF) γtk ∗ brHView γH Hs0 Hs0.length := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro HH #Hsy Hci
  imod token_alloc (GF := etcdDistGF) with ⟨%γtk, Htk⟩
  imod brHView_alloc (GF := etcdDistGF) Hs0 Hs0.length with ⟨%γH, Hv1, Hv2⟩
  ihave Hal := inv_alloc brHN E iprop(brHBody cl S h γH ∨ (token (GF := etcdDistGF) γtk ∗
    ∃ (Hs Hs' : WalHist) (m0 m0' : Nat), brHView γH Hs m0 ∗ brHView γH Hs' m0'))
  imod Hal $$ [HH Hv1 Hci] with #Hi
  · inext
    ileft
    unfold brHBody
    iexists Hs0, Hs0.length
    iframe HH Hv1
    isplitr
    · iexact Hsy
    isplitr
    · ipureintro; exact ⟨Nat.le_refl _, hok⟩
    iintro %j %hj
    have hj' : j = Hs0.length := Nat.le_antisymm hj.2 hj.1
    subst hj'
    iexists σ0
    isplitr
    · ipureintro; rw [List.take_length]; exact hσ
    iexact Hci
  imodintro
  iexists γH, γtk
  iframe Htk Hv2
  unfold brHInv
  iexact Hi

/-- (#92 (C)) **The provider of `brSlotAcc`** (`BtRSlotAcc.lean`; its docstring is the contract), from the slot at
`n`, at code's stage `s0Br n.γs`, the boot's read history `n.o.Hs`, the member's cluster (raft's durable log view,
K2, needs it). -/
theorem s0_brSlotAcc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ isCluster C.γ.cl srvClusterN -∗
      brSlotAcc C.γ.cl s0SlotN n.a n.γhw n.γhw2 n.o.Hs (s0Br n.γs) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) C.γ
  iintro #Hsl #Hcl
  unfold brSlotAcc
  isplitr
  -- (open)
  · iintro !> %E %hE2 Hbr Hlc Hnc
    obtain ⟨hE, hEc⟩ := hE2
    imod s0_openII C id walA L N n BrSt.closed E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hph, Hp, Hb, Hb0, HrS, Hw, Hcls⟩
    imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc HrS with HrS
    imod raftState_logViewE C.γ.cl id S srvClusterN (E \ ↑s0SlotN) hEc $$ [Hcl HrS] with ⟨HrS, %fp, %hf, -, #Hc⟩
    · iframe Hcl HrS
    ihave #Hsv : brSView C.γ.cl S $$ [Hc]
    · unfold brSView; iexists fp; iframe Hc; ipureintro; exact hf
    unfold compArmIIAt
    icases Hw with ⟨Hpu, Hci, >Hq, >Hq2⟩
    imodintro
    iframe Hnc Hq
    iintro %h %Hs0 %hh #HS Hkeep HH #Hsy
    obtain ⟨ha, hr, hok⟩ := hh
    imod later_exists_except0 $$ Hci with ⟨%σ0, Hci⟩
    icases Hci with ⟨>%hσ0, >#Hci⟩
    imod s0_brHAlloc C.γ.cl S h Hs0 σ0 L (E \ ↑s0SlotN) (by rw [hr]; exact hσ0) hok $$ HH Hsy []
      with ⟨%γH, %γtk, #Hi, Htk, Hv⟩
    · inext; ileft; iexact Hci
    imod ghostVar_update_halves (BrSt.opened γH) (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
    imod Hcls $$ %S %(BrSt.opened γH) Hp Hb0 [HrS] [HS Hq2 Hkeep Hi Htk] with -
    · inext; iexact HrS
    · inext
      dsimp only
      iexists h, γtk
      iframe Hkeep Hi Htk
      isplitr
      · ipureintro; exact ha
      try unfold walHdlCur
      ileft
      iframe HS Hq2
    imodintro
    iexists γH
    iframe Hv
    isplitl [Hph Hb]
    · unfold s0Br; iexists S; iframe Hph Hb
    iexists S, γtk, σ0
    iframe Hi Hsv Hci
    ipureintro; rw [hr]; exact hσ0
  isplitr
  -- (settle)
  · iintro !> %E %h %γH %hh Hbr #HS Hp2 Hnc
    obtain ⟨hE, ha⟩ := hh
    imod s0_openII C id walA L N n (BrSt.opened γH) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hph, Hp, Hb, Hb0, HrS, Hw, Hcls⟩
    unfold compArmIIAt
    imod later_exists_except0 $$ Hw with ⟨%h', Hw⟩
    imod later_exists_except0 $$ Hw with ⟨%γtk, Hw⟩
    icases Hw with ⟨>%ha', >Hcur, Hkeep, Hi, Htk⟩
    unfold walHdlCur
    icases Hcur with (⟨#HS', Hq2⟩ | ⟨%h0, -, #HS2⟩)
    rotate_left
    · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
    ihave %he := walHdl_SS n.γhw h h' (by rw [ha, ha']) $$ [HS HS']
    · iframe HS HS'
    subst he
    imodintro
    iframe Hnc Hp2 Hq2
    iintro #HS2
    imod Hcls $$ %S %(BrSt.opened γH) Hp Hb0 HrS [HS HS2 Hkeep Hi Htk] with -
    · inext
      dsimp only
      iexists h, γtk
      iframe Hkeep Hi Htk
      isplitr
      · ipureintro; exact ha'
      try unfold walHdlCur
      iright
      iexists h
      iframe HS HS2
    imodintro
    unfold s0Br
    iexists S
    iframe Hph Hb
  isplitr
  -- (close)
  · iintro !> %E %h %γH %Hs %m0 %hh Hbr Hv #HS Hp2 #Hsy Hlc Hnc
    obtain ⟨hE, hB, ha⟩ := hh
    imod s0_openII C id walA L N n (BrSt.opened γH) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hph, Hp, Hb, Hb0, HrS, Hw, Hcls⟩
    imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc Hw with Hw
    unfold compArmIIAt
    icases Hw with ⟨%h', %γtk, %ha', Hcur, Hkeep, #Hi, Htk⟩
    unfold walHdlCur
    icases Hcur with (⟨#HS', Hq2⟩ | ⟨%h0, -, #HS2⟩)
    rotate_left
    · iexfalso; iapply walHdl_PS $$ [Hp2 HS2]; iframe Hp2 HS2
    ihave %he := walHdl_SS n.γhw h h' (by rw [ha, ha']) $$ [HS HS']
    · iframe HS HS'
    subst he
    iunfold brHInv at Hi
    imod inv_acc hB $$ Hi with ⟨Hbd, Hclose⟩
    icases later_or.1 $$ Hbd with (Hbd | Htk')
    rotate_left
    · icases Htk' with ⟨>Htk', -⟩
      iexfalso; iapply token_exclusive $$ Htk Htk'
    iunfold brHBody at Hbd
    imod later_exists_except0 $$ Hbd with ⟨%Hs', Hbd⟩
    imod later_exists_except0 $$ Hbd with ⟨%m0', Hbd⟩
    icases Hbd with ⟨>HH, >Hv', -, Hp, Htie⟩
    icases brHView_agreeK γH Hs Hs' m0 m0' $$ [Hv Hv'] with ⟨%he, Hv, Hv'⟩
    · iframe Hv Hv'
    obtain ⟨e1, e2⟩ := he
    subst e1 e2
    imod Hclose $$ [Htk Hv Hv'] with -
    · inext; iright; iframe Htk; iexists Hs, Hs, m0, m0; iframe Hv Hv'
    icases Hp with >%hp
    ihave ⟨HH, #Hca⟩ := walHistH_closedAt h Hs true $$ [HH Hsy]
    · iframe HH Hsy
    imod ghostVar_update_halves (BrSt.shut Hs) (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
    imod Hcls $$ %S %(BrSt.shut Hs) Hp Hb0 HrS [HS Hq2 Hkeep Hca Htie] with -
    · inext
      dsimp only
      iexists h
      iframe HS Hq2 Hkeep Hca
      isplitr
      · ipureintro; exact ha'
      icases Htie $$ %Hs.length %(And.intro hp.1 (Nat.le_refl Hs.length)) with ⟨%σ0, %hr, Ht⟩
      rw [List.take_length] at hr
      iexists σ0
      iframe Ht
      ipureintro; exact hr
    imodintro
    iframe Hnc Hp2 HH
    unfold s0Br
    iexists S
    iframe Hph Hb
  -- (reopen)
  · iintro !> %E %Hs %hE2 Hbr Hlc Hnc
    obtain ⟨hE, hEc⟩ := hE2
    imod s0_openII C id walA L N n (BrSt.shut Hs) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hph, Hp, Hb, Hb0, HrS, Hw, Hcls⟩
    ihave Hw2 : ▷ (raftState C.γ.cl id S ∗ compArmIIAt C id n S (BrSt.shut Hs)) $$ [HrS Hw]
    · inext; iframe HrS Hw
    imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc Hw2 with ⟨HrS, Hw⟩
    imod raftState_logViewE C.γ.cl id S srvClusterN (E \ ↑s0SlotN) hEc $$ [Hcl HrS] with ⟨HrS, %fp, %hf, -, #Hc⟩
    · iframe Hcl HrS
    ihave #Hsv : brSView C.γ.cl S $$ [Hc]
    · unfold brSView; iexists fp; iframe Hc; ipureintro; exact hf
    unfold compArmIIAt
    icases Hw with ⟨%h0, %ha0, #HS0, Hq2, Hkeep0, -, %σ0, %hσ0, #Hci⟩
    imodintro
    iframe Hnc Hq2
    isplitl [Hkeep0]
    · iexists h0
      iframe HS0 Hkeep0
      ipureintro; exact ha0
    iintro %h %Hs0 %hh #HS2 Hkeep HH #Hsy
    obtain ⟨ha, hr, hok⟩ := hh
    imod s0_brHAlloc C.γ.cl S h Hs0 σ0 L (E \ ↑s0SlotN) (by rw [hr]; exact hσ0) hok $$ HH Hsy [Hci]
      with ⟨%γH, %γtk, #Hi, Htk, Hv⟩
    · inext; iexact Hci
    imod ghostVar_update_halves (BrSt.opened γH) (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
    imod Hcls $$ %S %(BrSt.opened γH) Hp Hb0 [HrS] [HS0 HS2 Hkeep Hi Htk] with -
    · inext; iexact HrS
    · inext
      dsimp only
      iexists h, γtk
      iframe Hkeep Hi Htk
      isplitr
      · ipureintro; exact ha
      try unfold walHdlCur
      iright
      iexists h0
      iframe HS0 HS2
    imodintro
    iexists γH
    iframe Hv
    isplitl [Hph Hb]
    · unfold s0Br; iexists S; iframe Hph Hb
    iexists S, γtk
    iframe Hi Hsv

/-- (#92 (C), E OK 7615988469; #92 7616101108) **Raft's boot-fix move at the slot** (`brH_bootFix` inside S0's slot):
after `bootstrap`'s restart branch (code's stage `.opened γH`, its view `(Hs, m0)`, the history synced to its end at
the current handle `h`, the second one-shot shot there: the restart post's form on all three paths), with the
vacancy armed: raft's state in arm (ii) moves from `S` to the `S'` the full history's tie names, the restart
history's invariant is re-allocated at `S'`, and both halves of the phase move to `.image S'` (the stage to
`.opened γH'`). The arm keeps its crash token `x` and its mark (`s0ArmMark`). Two later credits: the arm, under
the slot's later, and the history, under `brHN`'s. -/
theorem compBootFixR (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF)
    (hBF : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; letI : CrashGS etcdDistGF := L.goose_crashGS;
      raftBootFix.law (GF := etcdDistGF))
    (γH : GName) (Hs : WalHist) (m0 : Nat) (σ : StorContents) (x : CrashNames) (h : WalH etcdDistGF) (E : CoPset)
    (hE : (↑s0SlotN : CoPset) ⊆ E) (hB : (↑brHN : CoPset) ⊆ E \ ↑s0SlotN)
    (hN : (↑srvClusterN : CoPset) ⊆ E \ ↑s0SlotN) (ha : h.toWalA = n.a) (hσ : walRead Hs = some σ) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ s0Br n.γs (BrSt.opened γH) -∗ brHView γH Hs m0 -∗
      (∃ h0 : WalH etcdDistGF, walHdlS n.γhw h0 ∗ walHdlS n.γhw2 h) -∗ brSyncedLb h Hs.length -∗ £ 1 -∗ £ 1 -∗
      notCrashed (hC := L.goose_crashGS) -∗ isCluster C.γ.cl srvClusterN -∗ nodeVacantA C.γ.cl id x ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ nodeVacantA C.γ.cl id x ∗
        ∃ (S' : RaftState) (γH' : GName), ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S') ∗
          ghostVar (s0BrN n.γs) (1 : Qp).half (BrSt.opened γH') ∗ brHView γH' Hs Hs.length ∗
          wal.crashImageR C.γ.cl S' σ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : CrashGS etcdDistGF := L.goose_crashGS
  iintro #Hsl Hbr Hv ⟨%h0, #HS0, #HS2⟩ #Hsy Hlc1 Hlc2 Hnc #Hcl Hvac
  imod s0_openII C id walA L N n (BrSt.opened γH) E hE $$ Hsl Hbr Hnc
    with ⟨Hnc, %S, Hph, Hp, Hb, Hb0, HrS, Hw, Hcls⟩
  ihave Hx : iprop(▷ (raftState C.γ.cl id S ∗ compArmIIAt C id n S (BrSt.opened γH))) $$ [HrS Hw]
  · inext; iframe HrS Hw
  imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc1 Hx with ⟨HrS, Hw⟩
  unfold compArmIIAt
  icases Hw with ⟨%h', %γtk, %ha', Hcur, Hkeep, #Hi, Htk⟩
  unfold walHdlCur
  icases Hcur with (⟨-, Hq2⟩ | ⟨%h0', #HS0', #HS2'⟩)
  · iexfalso; iapply Perennial.EtcdGrove.Robust.walHdl_QS $$ [Hq2 HS2]; iframe Hq2 HS2
  ihave %he := walHdl_SS n.γhw2 h h' (by rw [ha, ha']) $$ [HS2 HS2']
  · iframe HS2 HS2'
  subst he
  imod brH_bootFix hBF C.γ.cl id x S h γH γtk Hs m0 σ (E \ ↑s0SlotN) hB hN hσ
    $$ Hi Htk Hv Hsy Hlc2 Hnc Hcl Hvac HrS with ⟨Hnc, Hvac, %S', %γH', %γtk', #Hi', Htk', Hv', HrS', #Hci⟩
  imod ghostVar_update_halves (S0Ph.image S') (s0PhN n.γs) _ _ $$ Hph Hp with ⟨Hph, Hp⟩
  imod ghostVar_update_halves (BrSt.opened γH') (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
  imod Hcls $$ %S' %(BrSt.opened γH') Hp Hb0 [HrS'] [HS0' HS2' Hkeep Hi' Htk'] with -
  · inext; iexact HrS'
  · inext
    dsimp only
    iexists h, γtk'
    iframe Hkeep Hi' Htk'
    isplitr
    · ipureintro; exact ha'
    try unfold walHdlCur
    iright
    iexists h0'
    iframe HS0' HS2'
  imodintro
  iframe Hnc Hvac
  iexists S', γH'
  iframe Hph Hb Hv' Hci

end s0br

end Robust
end etcd_dist
end EtcdGrove
end Perennial
