/- Register the lessor's initial domain once, before starting apply or RPCs. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePublish
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MainLoggerRunB

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem srvTag_boot (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (m : lease.Mode) (γl : GName) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (w : Option lease.LWin)
    (hγ : mvcc.api.mvccLeases E.γ = γl) (hpre : r.raft.pre = [])
    (hrow : E.lpRow ≠ none ↔ m = .revocable) (hpr : E.PrB ≠ fun _ _ => iprop(True))
    (ht : m = .revocable → ∀ id, id ∈ (kvLeases r.kv A).ids ↔ id ∈ L)
    (htg : E.rawTag = none := by rfl) :
    lease.leaseOwnW γl L I w ∗ lease.leaseRevokers γl L ∗ lease.lessorRdInv γl ∗ srvRLogLb r.raft A ⊢
    |={⊤}=> lease.leaseOwnW γl L I w ∗ lease.leaseHandles γl L ∗ apply.domainGate E ∗
      srvTag E r A ∗ □ (⌜m = .revocable⌝ -∗ etcd_dist.server.memberTag E r) := by
  subst γl
  unfold lease.leaseRevokers
  iintro ⟨Hu, ⟨Hh, Hd⟩, #Hi, #HA⟩
  by_cases h : E.lpRow = none
  · imodintro
    iframe Hu Hh
    isplitl [Hd]
    · iunfold apply.domainGate; iintro -; iexact Hd
    isplitr
    · iapply srvTag_none E r A h htg
    iintro !> %hm; exact absurd h (hrow.mpr hm)
  icases leaseOwnW_lendLast _ _ _ _ $$ Hu with ⟨%lr,%hs,%σ,%n,%hl,#Hpin,Ha,Hret⟩
  have he : leaseTags.matchesAt r A σ.1 := by
    unfold leaseTags.matchesAt
    rw [hpre, List.nil_append]
    exact fun id => (ht (hrow.mp h) id).trans (hl.2.2 id)
  imod leaseTags.alloc _ r A n σ he lr hs hl.1 hl.2.1 $$ [Hd HA Hi Hpin Ha] with ⟨Hw,Ha,#Hmon⟩
  · iframe Hd HA Hi Hpin Ha
  imodintro
  iframe Hh
  isplitl [Hret Ha]
  · iapply Hret; iexact Ha
  isplitr
  · iapply apply.domainGate_empty E (fun hr => hr.elim h hpr)
  isplitl
  · simp only [srvTag, ite_eq_left (show E.lpRow ≠ none ∨ E.rawTag ≠ none from .inl h)]
    simp only [rawPermit, htg]
    iframe Hw Hi
  iintro !> -
  iunfold etcd_dist.server.memberTag; iframe Hmon
  ipureintro; exact ⟨h,hpre⟩

end Perennial.EtcdGrove
