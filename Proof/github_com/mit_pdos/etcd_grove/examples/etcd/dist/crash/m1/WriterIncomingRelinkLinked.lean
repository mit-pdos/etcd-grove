/- I-L, I-B. Keep the snapshot image readable through the switch to the
restored store. On relink, put the claim and KVS fractions back into the
apply link and leave one lend quarter for the next withdrawal. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingInstallLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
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

/-- The Restore callback takes back the image shares at the update
that installs the new writer. Close with the same store's timer rule
and the state returned by the restore AU. -/
theorem incomingRestore_exchange [HasExt reflectExt] (M : CoPset) (hN : ↑incomingN ⊆ M)
    (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γs : KVSNames) (γr : ReadNames) (A : List EntryModel) (lw : GName)
    (t : ApplyState) (γm : MvccName) (ρ : GName) :
    let q := (1 : Qp).half.half
    incomingState incomingN g (incomingShares γ π d D γs γr A lw t) (incomingPermission γm d ρ) ∗
      ghostVar g (1 : Qp).half IncomingPhase.installed
      ={M,M ∖ ↑incomingN}=∗
        ghostVar d.γB.view q (sData d.P D) ∗ ghostVar d.γB.dls q (∅ : VData) ∗
        ghostVar d.γB.fkd q (fkVals D) ∗
        (wStQ γs q.half (kvModel γr.kv A) (crevOf γr.kv A) ∗ □ SnapshotRow.timer γm d ρ
          ={M ∖ ↑incomingN,M}=∗ ghostVar g (1 : Qp).half IncomingPhase.restored) := by
  intro q
  iintro H
  imod incomingState_exchange incomingN M hN g (incomingShares γ π d D γs γr A lw t)
    (incomingPermission γm d ρ) .installed .restored $$ H with ⟨Hl,Hback⟩
  isimp only [incomingShares] at Hl
  icases Hl with ⟨Hpin,Hv,Hdl,Hfk⟩
  imodintro
  simp only [q]; iframe Hv Hdl Hfk
  iintro ⟨⟨Hs,Hc⟩,#Htimer⟩
  iapply Hback
  simp only [incomingShares,incomingPermission]
  isplitl
  · iframe Hpin; iexists (none : Option (List mvcc.Change)); iframe Hs Hc
  imodintro; iexact Htimer

/-- The returned wand is precisely the withdrawal used by
SnapshotRow.packGuarded. The next successful open releases the quarter. -/
theorem incomingRelink [HasExt reflectExt] (g : GName) (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (D : Data)
    (γr : ReadNames) (A : List EntryModel) (lw : GName) (t : ApplyState) (ρ : GName)
    (k0 : Nat) (γil : GName) (E : apply.AEnv GF) (nm : SrvLate) (n : Nat)
    (hnm : nm.γs = E.γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0)
    (hn : n ≤ uint.nat t.p) (he : t.eff = t.p) (ha : uint.Z t.p = uint.Z γr.raft.ai0 + A.length)
    (hclaim : claimOfP d.P D = kvClaim γr.kv A) :
    let α := γ.withPh (futPhys π d.γB)
    let q := (1 : Qp).half.half
    let L := incomingShares (GF := GF) γ π d D E.γs γr A lw t
    let F := incomingPermission (GF := GF) E.γ d ρ
    incomingState incomingN g L F ∗ ghostVar g (1 : Qp).half IncomingPhase.restored ∗
      □ SnapshotRow.timer E.γ d ρ ∗ ghostVar γ.cur q α.ph ∗
      inv applyN (consInv α TRow.triv (crLink γr lw k0 γil)) ∗ lentOut lw nm n ∗ srvRLogLb γr.raft A
      ={⊤}=∗ applyThreadQ α q t ∗ apply.cmpRight true E (crevOf γr.kv A) ∗
        lendRead lw false ∗ (srvRetired ρ ={⊤}=∗ lendRead lw false) := by
  intro α q L F
  have hN : (↑incomingN : CoPset) ⊆ ⊤ := CoPset.subseteq_top
  have hM : (↑applyN : CoPset) ⊆ ⊤ ∖ ↑incomingN := by
    unfold applyN incomingN
    have hd := ndot_ne_disjoint nroot (show "apply" ≠ "server_incoming_snapshot" by decide)
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,fun e => hd p ⟨h,e⟩⟩
  iintro ⟨Hi,Hg,#Htimer,Hcur,#Hinv,Ho,#HA⟩
  iunfold incomingState at Hi
  ihave #Hstate := Hi
  imod incomingState_exchange incomingN ⊤ hN g L F .restored .linked $$ [Hg] with ⟨Hl,Hback⟩
  · iframe Hg; iExactEq Hstate; rfl
  isimp only [L, incomingShares] at Hl
  icases Hl with ⟨⟨Hst,Hck⟩,%pd,Hs,Hc⟩
  have hb : γr.raft = lateRN γr.raft.raft nm := by unfold lateRN; rw [hnm.2.2.1,hnm.2.2.2]
  ihave Hslot : lpSlotN γr.raft.raft nm α.ph t $$ [Hck]
  · iapply lpSlotN_intro γr.raft.raft nm α.ph t A (by rw [hnm.2.2.2]; exact ha.symm)
    isplitr; · rw [← hb]; iexact HA
    rw [hnm.2.1, ← hclaim]; iExactEq Hck; rfl
  imod crRelinkRightQE _ hM α q t γr lw k0 γil E nm n A pd hnm hn he ha
    $$ Hinv Ho Hs HA [Hc] Hslot [Hst Hcur] with ⟨Hth,Hlend,Hcmp⟩
  · iExactEq Hc; rfl
  · iunfold applyThreadQ; isplitl [Hst]; · iExactEq Hst; rfl
    iExactEq Hcur; rfl
  icases (lendHalf_split lw false).1 $$ Hlend with ⟨Ha,Hb⟩
  imod Hback $$ [Hb] with Hg
  · isplitl; · iExactEq Hb; rfl
    simp only [F,incomingPermission]; imodintro; iexact Htimer
  imodintro; iframe Hth Hcmp Ha
  iintro #Hret
  imod incomingState_exchange incomingN ⊤ hN g L F .linked .retired $$ [Hg] with ⟨Hb,Hclose⟩
  · iframe Hg; iExactEq Hstate; rfl
  imod Hclose $$ [] with -
  · simp only [L, F, incomingShares, incomingPermission]; iframe Hret
  imodintro; iExactEq Hb; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
