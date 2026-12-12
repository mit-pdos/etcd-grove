/- W63. The restart store retains the durable raft state through catch-up. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.Ops
public import Proof.go_etcd_io.raft.v3.BootFixFacts

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalAbs)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- I-W, I-R. The open handle carries the store identity and its pending half.
The physical handle predicate and the write and close families are parametric.
The store keeps exclusive ownership of raft's state. -/
def catchUpStore (C : CatchUpWI GF) (cl : Cluster) (id : w64) : CatchUpWI GF :=
  { C with WOw := fun γw wl w S σ =>
      iprop(∃ (a : WalA GF) (sd : w64 → IProp GF) (Hs0 : WalHist),
        storeInvR a γw cl id sd ∗ histSR γw Hs0 S ∗ allocPendR γw (1 : Qp).half ∗
        C.WOw γw wl w S σ ∗ ⌜∃ md H m, w = WalAbs.made md H m⌝) }

/-- I-CU. The record owns exactly the rows modified by catch-up at the last read.
Metadata stays with the caller. -/
def catchUpRecord (C : CatchUpWI GF) (γw : GName) (v : bootstrappedWAL) (w : WalAbs)
    (S : RaftState) : IProp GF :=
  iprop(C.WOw γw v.w' w S (walLastRead w) ∗ walRecRowsC (walLastRead w) v)

theorem split_holds (C : CatchUpWI GF) : cu.split.law C (catchUpRecord C) := by
  intro γw v w S
  unfold catchUpRecord
  constructor
  · iintro ⟨Hw, Hr⟩
    iexists (walLastRead w)
    iframe Hw Hr
    ipureintro
    rfl
  · iintro ⟨%σ, Hw, Hr, %he⟩
    subst σ
    iframe

theorem made_holds (C : CatchUpWI GF) (cl : Cluster) (id : w64) :
    cu.made.law (catchUpStore C cl id) := by
  intro γw wl w S σ
  simp only [catchUpStore]
  iintro ⟨%a, %sd, %Hs, -, -, -, -, H⟩
  iexact H

variable [StorageModel GF] [raft_sem : go_etcd_io.raft.v3.Assumptions]

theorem raftView_holds (C : CatchUpWI GF) (cl : Cluster) (id : w64) :
    cu.raftView.law (catchUpStore C cl id) cl := by
  intro γw wl w S σ l ci e rt c E hE hW hi hi64 hl hb hc hrt
  simp only [catchUpStore]
  iintro ⟨⟨%a, %sd, %Hs, #Hinv, #Hhist, Hp, Hw, %hm⟩, Hnc, Hlc, #Hcl, #Hlb, #Hcat⟩
  have hC : (↑srvClusterN : CoPset) ⊆ E ∖ ↑walStoreRN := by
    have hd : (↑srvRaftN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    intro p hp
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨hE p hp, fun hw => hd p ⟨srvClusterN_sub p hp, hw⟩⟩
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with (Hcore | Hlent | ⟨#Hcr, -⟩)
  rotate_left
  · iunfold storeLentR at Hlent
    icases Hlent with ⟨%h, %m, -, -, -, -, Ha⟩
    iexfalso
    iapply allocPendR_allocatedR γw _ $$ Hp Ha
  · iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeCoreR at Hcore
  icases Hcore with ⟨%w', %p, %Hs', %S', Hbody, Hraft⟩
  iunfold storeCoreTR at Hbody
  icases Hbody with ⟨Habs, Hrep, #Hsr, Hct, Hpin, #Hcert⟩
  icases histSR_agree γw _ _ _ _ $$ Hhist Hsr with %he
  obtain ⟨rfl, rfl⟩ := he
  iunfold storeRaftR at Hraft
  icases Hraft with (⟨Hrs, Hpend⟩ | Ha)
  rotate_left
  ·
    iexfalso
    iapply allocPendR_allocatedR γw _ $$ Hp Ha
  imod raftState_bootFixCommit cl srvClusterN _ hC id S l ci e hi hi64 hl hb $$ [Hrs] with ⟨Hrs, %hmiss⟩
  · iframe Hcl Hlb Hrs
  ihave Hview : |={E ∖ ↑walStoreRN}=> raftState cl id S ∗
      (⌜plogTermAt S.base S.ents (W64 ci) = some e.term⌝ -∗
        ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ ci ≤ (fp ++ S.ents).length⌝ ∗
          isCommittedLogLb cl (strip ((fp ++ S.ents).take ci))) $$ [Hrs]
  · by_cases heq : plogTermAt S.base S.ents (W64 ci) = some e.term
    · imod raftState_bootFixLog cl srvClusterN _ hC id S l ci e rt c hi hi64 hl hc hrt heq
        $$ [Hrs] with ⟨Hrs, Hlog⟩
      · iframe Hcl Hlb Hcat Hrs
      imodintro
      iframe Hrs
      iintro _
      iexact Hlog
    · imodintro
      iframe Hrs
      iintro %heq'
      exact absurd heq' heq
  imod Hview with ⟨Hrs, Hlog⟩
  imod Hclose $$ [Habs Hrep Hct Hpin Hrs Hpend] with -
  · inext
    ileft
    iunfold storeCoreR
    iexists w', p, Hs, S
    isplitr [Hrs Hpend]
    · iunfold storeCoreTR
      iframe Habs Hrep Hsr Hct Hpin Hcert
    · iunfold storeRaftR
      ileft
      iframe
  imodintro
  iframe Hnc Hlog
  isplitl
  · iexists a, sd, Hs
    iunfold storeInvR
    iframe Hinv Hhist Hp Hw
    ipureintro
    exact hm
  · ipureintro
    exact hmiss

#print axioms raftView_holds
#print axioms split_holds
#print axioms made_holds

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
