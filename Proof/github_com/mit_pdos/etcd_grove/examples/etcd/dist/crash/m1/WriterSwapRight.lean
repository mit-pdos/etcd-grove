/- Snapshot installation with the compaction loan. SetBackend extracts the
old revision share before the apply thread opens its KV row. Restore joins
the two eighths, updates the quarter, and splits it back at the new link. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 880000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The published mirror and the lent slot refer to the same server.
The old claim slot can be retired independently of the compaction share. -/
def crSwapOut (γr : ReadNames) (lw : GName) (E : apply.AEnv GF)
    (π : ApplyPhys) (st : ApplyState) : IProp GF :=
  iprop(unbumpWit lw ∗ ∃ (nm : SrvLate) (v : mvcc.Log × Option (List mvcc.Change)),
    ⌜nm.γs = E.γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0⌝ ∗
    ghostVar E.γs.st (1 : Qp).half.half.half v ∗ lentOut lw nm (uint.nat st.p) ∗
    lpSlotN γr.raft.raft nm π st ∗
    (∀ c : Int, apply.cmpRight true E c -∗ crOwn E.γs c))

/-- At the SetBackend update use the incoming half from batchWrites_alloc.
Only the old link's eighth goes into the wand carried to KV.Restore. -/
theorem crSwapRight (γ : ApplyNames) (γr : ReadNames) (lw : GName) (k0 : Nat) (γil : GName)
    (E : apply.AEnv GF) (π : ApplyPhys) (s s' : ApplyState) (A : List EntryModel)
    (h0 : γr.raft.ai0 = W64 0) (hps : s'.pending = false)
    (he : s'.eff = s'.p) (hp : s'.p = π.m0.1)
    (hA : uint.Z s'.p = uint.Z γr.raft.ai0 + A.length) :
    srvLatePub lw γr E ∗ lendHalf lw false ∗ unbumpWit lw ∗ lsOwn π ∗ lastWriteHalf π.q π.m0.1 ∗
      srvRLogLb γr.raft A ∗ consLk γ (crLink γr lw k0 γil) s ⊢
      |==> (consLk (γ.withPh π) (crLink γr lw k0 γil) s' ∗ crSwapOut γr lw E γ.ph s) := by
  iintro ⟨#Hpub,Hh,Hu,Hls,Hin,#HA,HL⟩
  imod crSwap γ γr lw k0 γil π s s' A h0 hps he hp hA
    $$ [$Hh $Hu $Hls $Hin $HA $HL] with ⟨HL,Hu,%nm,%v,%d,Hm,Ho,Hcr,Hslot⟩
  iunfold srvLatePub at Hpub
  icases Hpub with ⟨%n,#Hp,%hn⟩
  iunfold lentOut at Ho
  icases Ho with ⟨#Hp',Ho⟩
  iunfold latePub at Hp Hp'
  icombine Hp Hp' gives %heq
  have he' := Option.some_inj.mp heq.2
  subst n
  imodintro
  isplitl [HL]; · iexact HL
  iunfold crSwapOut
  iframe Hu
  iexists nm,v
  isplitr; · ipureintro; exact hn
  isplitl [Hm]; · rw [← hn.1]; iexact Hm
  isplitl [Ho]; · iunfold lentOut; iunfold latePub; iframe Hp Ho
  isplitl [Hslot]; · iexact Hslot
  iintro %c Happly
  ihave Happly : ghostVar (GF := GF) nm.γs.cr (1 : Qp).half.half.half c $$ [Happly]
  · rw [hn.1]; iExactEq Happly; rfl
  icases crAssemble nm c d $$ [$Happly $Hcr] with ⟨-,Hfull⟩
  rw [← hn.1]; iexact Hfull

/-- Relink while the caller holds the snapshot handoff invariant open. -/
theorem crRelinkRightQE (M : CoPset) (hM : ↑applyN ⊆ M)
    (γ : ApplyNames) (q : Qp) (s : ApplyState) (γr : ReadNames)
    (lw : GName) (k0 : Nat) (γil : GName) (E : apply.AEnv GF) (nm : SrvLate)
    (n : Nat) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hnm : nm.γs = E.γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0)
    (hn : n ≤ uint.nat s.p) (he : s.eff = s.p) (ha : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ⊢ lentOut lw nm n -∗
      ghostVar E.γs.st (1 : Qp).half.half.half (kvModel γr.kv A, pd) -∗ srvRLogLb γr.raft A -∗
      crOwn E.γs (crevOf γr.kv A) -∗ lpSlotN γr.raft.raft nm γ.ph s -∗
      applyThreadQ γ q s ={M}=∗ applyThreadQ γ q s ∗ lendHalf lw false ∗
        apply.cmpRight true E (crevOf γr.kv A) := by
  obtain ⟨hγs,hγk,hpre,hai⟩ := hnm
  have hbase : γr.raft = lateRN γr.raft.raft nm := by unfold lateRN; rw [hpre,hai]
  have hok : ixLinkOk s (uint.Z nm.ai0 + A.length) := by left; rw [hai,he,ha]; exact ⟨Int.le_refl _, Int.le_refl _⟩
  iintro #Hinv Ho Hm #Hlb Hcr Hsl Hst
  ihave Hm : ghostVar (GF := GF) nm.γs.st (1 : Qp).half.half.half (kvModel nm.γk A, pd) $$ [Hm]
  · rw [hγs,hγk]; iexact Hm
  ihave Hcr : crOwn (GF := GF) nm.γs (crevOf γr.kv A) $$ [Hcr]
  · rw [hγs]; iexact Hcr
  imod inv_acc hM $$ Hinv with ⟨Hi,Hclose⟩
  imod Hi with Hi
  iunfold applyThreadQ at Hst
  icases Hst with ⟨Hst,Hcu⟩
  icases consInv_openQ (Lk := crLink γr lw k0 γil) γ q $$ [$Hi $Hcu] with
    ⟨Hcu,Hci,%l,%s0,%mi,%w,Hi,Hr,#Hir,HL⟩
  icases Hi with (Hi | Hfz)
  rotate_left
  · iexfalso; iapply frozen_thread_false $$ [$Hfz $Hst]
  iunfold consInvAt at Hi
  icases Hi with ⟨Hk,Hs,Hrest⟩
  icombine Hst Hs gives %Heq
  obtain ⟨_,rfl⟩ := Heq
  imod crRestore γ γr lw k0 γil nm n s A pd hbase hn hok he ha
    $$ [$Ho $Hm $Hlb $Hcr $Hsl $HL] with ⟨HL,Hlh,Happly⟩
  imod Hclose $$ [Hci Hr HL Hk Hs Hrest] with -
  · inext
    iapply consInv_close (Lk := crLink γr lw k0 γil) γ l s s mi w (Int.le_refl _) s.eff s.p ⟨rfl,rfl⟩
    iframe Hci Hr Hir HL
    ileft
    iunfold consInvAt
    isplitl [Hk]; · iexact Hk
    isplitl [Hs]; · iexact Hs
    iexact Hrest
  imodintro
  isplitl [Hst Hcu]; · iunfold applyThreadQ; iframe Hst Hcu
  isplitl [Hlh]; · iexact Hlh
  iExactEq Happly; unfold apply.cmpRight apply.cmpShare; rw [hγs]; rfl

/-- At the incoming generation put the restored mirror and one eighth
back in the link. Apply keeps the other eighth on return. -/
theorem crRelinkRightQ (γ : ApplyNames) (q : Qp) (s : ApplyState) (γr : ReadNames)
    (lw : GName) (k0 : Nat) (γil : GName) (E : apply.AEnv GF) (nm : SrvLate)
    (n : Nat) (A : List EntryModel) (pd : Option (List mvcc.Change))
    (hnm : nm.γs = E.γs ∧ nm.γk = γr.kv ∧ nm.pre = γr.raft.pre ∧ nm.ai0 = γr.raft.ai0)
    (hn : n ≤ uint.nat s.p) (he : s.eff = s.p) (ha : uint.Z s.p = uint.Z γr.raft.ai0 + A.length) :
    inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ⊢ lentOut lw nm n -∗
      ghostVar E.γs.st (1 : Qp).half.half.half (kvModel γr.kv A, pd) -∗ srvRLogLb γr.raft A -∗
      crOwn E.γs (crevOf γr.kv A) -∗ lpSlotN γr.raft.raft nm γ.ph s -∗
      applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q s ∗ lendHalf lw false ∗
        apply.cmpRight true E (crevOf γr.kv A) :=
  crRelinkRightQE ⊤ CoPset.subseteq_top γ q s γr lw k0 γil E nm n A pd hnm hn he ha

end Perennial.EtcdGrove.etcd_dist.Skel
