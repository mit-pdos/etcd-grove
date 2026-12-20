/- Pass the fresh backend's timer through MVCC New and the first publication. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshInitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartInterval2Linked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- Keep the persistent read rule in New's return value. The store can
then use it when it transfers the live timer to SnapshotRow.timer. -/
theorem freshPhaseTicket_handoff (γr : ReadNames) (π : ApplyPhys) (d : mvcc.KBReal)
    (D : Data) (γs : KVSNames) (lw gr ρ : GName) :
    freshPhaseTicket (GF := GF) γr π d D γs lw gr ρ .installed ⊢
      newStoreHandoff d D mvccStart.log mvccStart.crev (⊤ ∖ ↑incomingN)
        (fun γm r => iprop(freshPhaseTicket γr π d D γs lw gr ρ (.pending γm r) ∗
          □ TimerSlot.readRule γm d r)) := by
  let L := freshPhaseShares (GF := GF) π d D γs lw
  let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
  haveI : ∀ g, Persistent (freshPhaseState incomingN g L F) := by
    intro g; unfold freshPhaseState; infer_instance
  unfold freshPhaseTicket
  iintro ⟨%g,Hi,Hg⟩
  ihave #Hi : freshPhaseState incomingN g L F $$ [Hi]
  · iExactEq Hi; rfl
  ihave H := freshPhaseState_handoff γr π d D γs lw gr ρ g $$ [Hg]
  · iframe Hg; iExactEq Hi; rfl
  iunfold newStoreHandoff at H
  iunfold newStoreHandoff
  imod H with ⟨Hpre,Hback⟩
  imodintro; iframe Hpre
  iintro %γm %r ⟨#Hread,Hlive,Hst⟩
  imod Hback $$ %γm %r [$Hread $Hlive $Hst] with Hg
  imodintro; isplitl [Hg]
  · iexists g; iframe Hg; iExactEq Hi; rfl
  iintro !>; iexact Hread

/-- The fresh log is empty. Split the writer's log share between the
caller and the observer while the store is visible only through the timer. -/
theorem freshPhaseTicket_to_kvs [HasExt reflectExt] (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw gr ρ : GName) (kv : GoInterface) (γm : MvccName)
    (Pk : IProp GF) (r k : GName) (hlog : γr.kv.log0 = [[], []]) :
    freshPhaseTicket γr π d D γs lw gr ρ (.pending γm r) ∗ □ TimerSlot.readRule γm d r ∗
      isMvcc kv γm ∗ newServerStoreFreshA γs ∗ srvRLogLb γr.raft [] ∗ ⧖ (mvcc.logCh mvccStart.log) ∗
      □ (∀ N : CoPset, ⌜↑mvccN ⊆ N⌝ -∗ TimerSlot.live r -∗ TimerSlot.observing γm d k ={N}=∗
          mvccBackend γm TimerSlot.quarter (etcdStorage d) Pk) ={⊤}=∗
    freshPhaseTicket γr π d D γs lw gr ρ .restored ∗ kvStoreInv kv γm γr false γs ∗
      □ SnapshotRow.timer γm d ρ ∗
      ghostVar γs.st (1 : Qp).half.half (mvccStart.log, (none : Option (List mvcc.Change))) ∗
      crOwn γs mvccStart.crev ∗
      (∀ N : CoPset, ⌜↑SnapshotRow.timerN ⊆ N⌝ -∗ ⌜↑mvccN ⊆ N⌝ -∗ srvRetired ρ -∗
        TimerSlot.observing γm d k ={N}=∗ mvccBackend γm TimerSlot.quarter (etcdStorage d) Pk) := by
  let L := freshPhaseShares (GF := GF) π d D γs lw
  let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
  haveI : ∀ g, Persistent (freshPhaseState incomingN g L F) := by
    intro g; unfold freshPhaseState; infer_instance
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  have heq : kvModel γr.kv [] = mvccStart.log := hlog
  have hp : ([[], []] : mvcc.Log) <+: kvModel γr.kv [] := by rw [heq]; exact List.prefix_refl _
  have hk : mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv []) := by
    rw [kvModel_nil, hlog]
    intro cs hcs k v l h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
    rcases hcs with rfl | rfl <;> simp at h
  unfold freshPhaseTicket
  iintro ⟨⟨%g,Hi,Hg⟩,#Hread,#Hmv,Hf,#HA,#Hrc,#Hret⟩
  ihave #Hi : freshPhaseState incomingN g L F $$ [Hi]
  · iExactEq Hi; rfl
  imod freshPhaseState_exchange incomingN ⊤ CoPset.subseteq_top g L F (.pending γm r) .restored
    $$ [$Hi $Hg] with ⟨Hl,Hback⟩
  isimp only [L,freshPhaseShares] at Hl
  icases Hl with ⟨Hun,Hlive,Hst⟩
  have step := restartPending_to_snapshotRow Hp (⊤ ∖ ↑incomingN) kv γm γr γs d Pk ρ r k [] mvccStart.crev hp ⟨hk, by rw [kvModel_nil, hlog]; exact noDupKeysPerRev_boot⟩ rfl
  rw [heq] at step
  imod step $$ [Hst Hf Hlive] with ⟨#Hkv,#Htimer,Hw,Hcr,HretOut⟩
  · iframe Hmv Hf HA Hrc Hlive Hread Hret
    isplitl [Hst]; · iExactEq Hst; rfl
    ileft; ipureintro; rfl
  iunfold wSt at Hw; iunfold wStQ at Hw
  icases Hw with ⟨Hs,Hc⟩
  icases (ghostVar_split_half γs.st (1 : Qp).half _).1 $$ Hs with ⟨Hs,Hs'⟩
  imod Hback $$ [Hun Hs' Hc] with Hg
  · simp only [L,F,freshPhaseShares,freshPhasePermission]
    iframe Hun Hs' Hc
    iintro !>; iexists kv, γm, false; iframe Hkv Htimer
  imodintro; iframe Hkv Htimer Hs Hcr HretOut
  iexists g; iframe Hg; iExactEq Hi; rfl

/-- Open the timer and publish under the remaining mask. The link takes
one eighth of the log and revision. Each future snapshot can retrieve
the timer's lend share once the old backend retires. -/
theorem freshPhaseTicket_publish (Hp : mvcc.api.persistent.law (GF := GF))
    (γr : ReadNames) (γA : ApplyNames) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (lw gr ρ : GName) (kv : GoInterface) (γm : MvccName)
    (q : Qp) (k0 : Nat) (γi : GName) (s : ApplyState)
    (h0 : γr.raft.ai0 = W64 0) (he : s.eff = s.p) (hs : s.p = W64 0)
    (hlog : γr.kv.log0 = [[], []]) :
    freshPhaseTicket γr γA.ph d D γs lw gr ρ .restored ∗ kvStoreInv kv γm γr false γs ∗
      □ SnapshotRow.timer γm d ρ ∗ freshRestHot gr ∗
      inv applyN (consInv γA TRow.triv (crLink γr lw k0 γi)) ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      dghostVar γi (DFrac.own (1 : Qp).half) false ∗ applyThreadQ γA q s ∗ bootEnded γA ∗
      srvRLogLb γr.raft [] ∗ dghostVar γA.ph.ck (DFrac.own lpQ) (W64 0) ∗
      lastWriteHalf γA.ph.q γA.ph.m0.1 ∗ crOwn γs mvccStart.crev ={⊤}=∗
    (∃ nm : SrvLate, latePub lw nm ∗
      ⌜nm.γs = γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝) ∗
      lendRead lw false ∗ (srvRetired ρ ={⊤}=∗ lendRead lw false) ∗ unbumpWit lw ∗
      dghostVar γi DFrac.discard true ∗ applyThreadQ γA q s ∗
      ghostVar γs.cr (1 : Qp).half.half.half mvccStart.crev ∗
      wStQ γs (1 : Qp).half.half.half mvccStart.log mvccStart.crev := by
  let L := freshPhaseShares (GF := GF) γA.ph d D γs lw
  let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
  haveI : ∀ g, Persistent (freshPhaseState incomingN g L F) := by
    intro g; unfold freshPhaseState; infer_instance
  haveI := Hp.1 kv γm
  haveI : Persistent (kvStoreInv (GF := GF) kv γm γr false γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  have hM : (↑applyN : CoPset) ⊆ ⊤ ∖ ↑incomingN := by
    unfold applyN incomingN
    have hd := ndot_ne_disjoint nroot (show "apply" ≠ "server_incoming_snapshot" by decide)
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun e => hd p ⟨h,e⟩⟩
  have hA : uint.Z s.p = uint.Z γr.raft.ai0 + ([] : List EntryModel).length := by simp [hs,h0]
  have heq : kvModel γr.kv [] = mvccStart.log := hlog
  iintro ⟨Hticket,#Hkv,#Htimer,#Hhot,#Hinv,Hun,Hk,Ht,#He,#HA,Hck,Hlast,Hcr⟩
  iunfold freshPhaseTicket at Hticket
  icases Hticket with ⟨%g,Hi,Hg⟩
  ihave #Hi : freshPhaseState incomingN g L F $$ [Hi]
  · iExactEq Hi; rfl
  imod freshPhaseState_exchange incomingN ⊤ CoPset.subseteq_top g L F .restored .linked
    $$ [$Hi $Hg] with ⟨Hl,Hback⟩
  isimp only [L,freshPhaseShares] at Hl
  icases Hl with ⟨Hun',Hs,Hc⟩
  icombine Hun Hun' as Hlw
  icases (ghostVar_split_half γs.st (1 : Qp).half.half _).1 $$ Hs with ⟨Hs1,Hs2⟩
  have pub := crPublishAtQ (GF := GF) _ hM γA q TRow.triv lw γr k0 γi γs s [] none h0 he hA
  rw [heq, show kvClaim γr.kv [] = W64 0 from rfl, show crevOf γr.kv [] = mvccStart.crev from rfl] at pub
  imod pub $$ [$Hinv $Hlw $Hk $Ht $He $Hs1 $HA $Hck $Hlast $Hcr]
    with ⟨%nm,#Hpub,%hn,Hlend,Hu,#Hinst,Ht,Hrev⟩
  icases (lendHalf_split lw false).1 $$ Hlend with ⟨Ha,Hb⟩
  have hb : γr.raft = lateRN γr.raft.raft nm := by unfold lateRN; rw [hn.2.2.1,hn.2.2.2]
  imod Hback $$ [Hb] with Hg
  · isplitl; · iExactEq Hb; rfl
    simp only [F,freshPhasePermission]
    iintro !>; iexists kv, γm, false, nm
    rw [hn.1]; iframe Hkv Htimer Hpub Hhot
    ipureintro; exact ⟨hb,hn.2.1⟩
  imodintro
  iframe Ha Hu Hinst Ht Hrev
  isplitr
  · iexists nm; iframe Hpub; ipureintro; exact hn
  isplitr [Hs2 Hc]
  · iintro #Hret
    imod freshPhaseState_exchange incomingN ⊤ CoPset.subseteq_top g L F .linked .retired
      $$ [$Hi $Hg] with ⟨Hb,Hclose⟩
    imod Hclose $$ [] with -
    · simp only [L,F,freshPhaseShares,freshPhasePermission]; iframe Hret
    imodintro; iExactEq Hb; rfl
  iunfold wStQ; iframe Hs2 Hc

end Perennial.EtcdGrove.etcd_dist.Skel
