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
both halves of the stage (they agree), the arm's WAL side at it under the later, and the closing: at any stage `st'`
(the slot's half and its WAL side), the slot closed (with its own credit), code's phase half back. -/
theorem s0_openII (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) (st : BrSt) (E : CoPset)
    (hE : (↑s0SlotN : CoPset) ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ s0Br n.γs st -∗ notCrashed (hC := L.goose_crashGS) ={E, E \ ↑s0SlotN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ∃ S : RaftState,
        ghostVar (s0BrN n.γs) (1 : Qp).half st ∗ ghostVar (s0BrN n.γs) (1 : Qp).half st ∗
        ▷ compArmIIAt C id n S st ∗
        (∀ st' : BrSt, ghostVar (s0BrN n.γs) (1 : Qp).half st' -∗ ▷ compArmIIAt C id n S st' ={E \ ↑s0SlotN, E}=∗
          ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.image S)) := by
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
  iframe Hb Hb0 Hw
  iintro %st' Hb1 Hw1
  imod Hcls $$ [Hlc Hc Hp Hm HrS Htk Hrl Hsv Hb1 Hw1] with -
  · inext
    ileft
    iframe Hlc
    iright
    iframe Hc
    iexists S0Ph.image S
    iframe Hp
    try dsimp only [s0ArmAt, s0Arm2At]
    iframe Hsv
    iexists x, st'
    iframe Hm HrS Htk Hb1 Hw1 Hrl
  imodintro
  iexact Hph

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
  ihave Hal := inv_alloc brHN E iprop(brHBody cl S h γH ∨ token (GF := etcdDistGF) γtk)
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
`n`, at code's stage `s0Br n.γs`, the boot's read history `n.o.Hs`. -/
theorem s0_brSlotAcc (C : MemberCl) (id : w64) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (L : GooseLocalGS etcdDistGF) (N : CompN) (n : CompRN etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⊢ s0SrvK C id walA L N n -∗ brSlotAcc s0SlotN n.a n.γhw n.γhw2 n.o.Hs (s0Br n.γs) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro #Hsl
  unfold brSlotAcc
  isplitr
  -- (open)
  · iintro !> %E %hE Hbr Hnc
    imod s0_openII C id walA L N n BrSt.closed E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hb, Hb0, Hw, Hcl⟩
    unfold compArmIIAt
    icases Hw with ⟨Hpu, Hci, >Hq, >Hq2⟩
    imodintro
    iframe Hnc Hq
    iintro %h %Hs0 %hh #HS Hkeep HH #Hsy
    obtain ⟨ha, hr, hok⟩ := hh
    imod later_exists_except0 $$ Hci with ⟨%σ0, Hci⟩
    icases Hci with ⟨>%hσ0, Hci⟩
    imod s0_brHAlloc C.γ.cl S h Hs0 σ0 L (E \ ↑s0SlotN) (by rw [hr]; exact hσ0) hok $$ HH Hsy [Hci]
      with ⟨%γH, %γtk, #Hi, Htk, Hv⟩
    · inext; ileft; iexact Hci
    imod ghostVar_update_halves (BrSt.opened γH) (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
    imod Hcl $$ %(BrSt.opened γH) Hb0 [HS Hq2 Hkeep Hi Htk] with Hph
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
    unfold s0Br
    iexists S
    iframe Hph Hb
  isplitr
  -- (settle)
  · iintro !> %E %h %γH %hh Hbr #HS Hp2 Hnc
    obtain ⟨hE, ha⟩ := hh
    imod s0_openII C id walA L N n (BrSt.opened γH) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hb, Hb0, Hw, Hcl⟩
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
    imod Hcl $$ %(BrSt.opened γH) Hb0 [HS HS2 Hkeep Hi Htk] with Hph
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
    imod s0_openII C id walA L N n (BrSt.opened γH) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hb, Hb0, Hw, Hcl⟩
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
    icases later_or.1 $$ Hbd with (Hbd | >Htk')
    rotate_left
    · iexfalso; iapply token_exclusive $$ Htk Htk'
    imod Hclose $$ [Htk] with -
    · inext; iright; iexact Htk
    iunfold brHBody at Hbd
    imod later_exists_except0 $$ Hbd with ⟨%Hs', Hbd⟩
    imod later_exists_except0 $$ Hbd with ⟨%m0', Hbd⟩
    icases Hbd with ⟨>HH, >Hv', -, Hp, Htie⟩
    icases brHView_agree γH Hs Hs' m0 m0' $$ [Hv Hv'] with %he
    · iframe Hv Hv'
    obtain ⟨e1, e2⟩ := he
    subst e1 e2
    icases Hp with >%hp
    ihave ⟨HH, #Hca⟩ := walHistH_closedAt h Hs true $$ [HH Hsy]
    · iframe HH Hsy
    imod ghostVar_update_halves (BrSt.shut Hs) (s0BrN n.γs) _ _ $$ Hb Hb0 with ⟨Hb, Hb0⟩
    imod Hcl $$ %(BrSt.shut Hs) Hb0 [HS Hq2 Hkeep Hca Htie] with Hph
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
  · iintro !> %E %Hs %hE Hbr Hlc Hnc
    imod s0_openII C id walA L N n (BrSt.shut Hs) E hE $$ Hsl Hbr Hnc with ⟨Hnc, %S, Hb, Hb0, Hw, Hcl⟩
    imod lc_fupd_elim_later (E := E \ ↑s0SlotN) $$ Hlc Hw with Hw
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
    imod Hcl $$ %(BrSt.opened γH) Hb0 [HS0 HS2 Hkeep Hi Htk] with Hph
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
    unfold s0Br
    iexists S
    iframe Hph Hb

end s0br

end Robust
end etcd_dist
end EtcdGrove
end Perennial
