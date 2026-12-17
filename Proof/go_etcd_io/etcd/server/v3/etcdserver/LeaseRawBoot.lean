/- Register the lessor's initial domain once, before starting apply or RPCs. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePublish
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- At ordinary boot the lessor supplies the first journal entry. The new
gate is at the same table, so its writer stays with the apply thread. -/
theorem srvTag_raw_boot (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (δ γl : GName) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (w : Option lease.LWin)
    (hγ : mvcc.api.mvccLeases E.γ = γl) (hl : E.lm = r.kv.lm)
    (hrow : E.lpRow = none)
    (htag : E.rawTag = if r.kv.lm = .revocable then
      some (δ,leaseTags.writer (GF := GF) (mvcc.api.mvccLeases E.γ) r) else none)
    (ht : ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ id ∈ L) :
    leaseTags.permit δ ∗ (∀ W : List EntryModel → IProp GF, leaseTags.gate δ W L) ∗
      lease.leaseOwnW γl L I w ∗ lease.leaseRevokers γl L ∗ lease.lessorRdInv γl ∗ srvRLogLb r.raft A ⊢
    |={⊤}=> lease.leaseOwnW γl L I w ∗ lease.leaseHandles γl L ∗ apply.domainGateAt E L ∗
      srvTag E r A ∗ srvJournal E r := by
  subst γl
  unfold lease.leaseRevokers
  iintro ⟨Hp,Hg,Hu,⟨Hh,Hd⟩,#Hi,#HA⟩
  by_cases hm : r.kv.lm = .revocable
  rotate_left
  · rw [ite_eq_right hm] at htag
    imodintro
    iframe Hu Hh
    isplitl [Hd]
    · simp only [apply.domainGateAt, htag, apply.domainGate]; iintro -; iexact Hd
    isplitr
    · iapply srvTag_none E r A hrow htag
    iunfold srvJournal; iintro !> %hr; contradiction
  rw [ite_eq_left hm] at htag
  have hne : E.rawTag ≠ none := by rw [htag]; simp
  icases leaseOwnW_lendLast _ _ _ _ $$ Hu with ⟨%lr,%hs,%σ,%n,%hsig,#Hpin,Ha,Hret⟩
  have he : leaseTags.matchesAt r A σ.1 := fun id => (ht id).trans (hsig.2.2 id)
  imod leaseTags.alloc _ r A n σ he lr hs hsig.1 hsig.2.1 $$ [Hd HA Hi Hpin Ha] with ⟨Hw,Ha,#Hmon⟩
  · iframe Hd HA Hi Hpin Ha
  imodintro
  iframe Hh
  isplitl [Hret Ha]
  · iapply Hret; iexact Ha
  isplitl [Hg]
  · simp only [apply.domainGateAt, htag]
    iapply Hg
  isplitl
  · simp only [srvTag, ite_eq_left (show E.lpRow ≠ none ∨ E.rawTag ≠ none from .inr hne)]
    simp only [rawPermit, htag]
    iframe Hw Hi Hp
    ipureintro; exact ⟨trivial,hl.trans hm⟩
  iunfold srvJournal; iintro !> -
  iframe Hmon; ipureintro; exact Or.inr hne

end Perennial.EtcdGrove
