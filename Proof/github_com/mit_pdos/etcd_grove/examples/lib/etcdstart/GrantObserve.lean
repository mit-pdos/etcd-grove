/- A revocable member's local lessor journal orders listings after a grant. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantBarrier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.GrantReceipt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadyPublished
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeasesOn

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcdstart
open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver etcd_dist
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem grantLogFacts (γ : ServerRaftNames) (k : KVNames) :
    kvInv (GF := GF) γ k ⊢ |={⊤}=> ⌜uint.Z k.c0 ≤ uint.Z γ.ai0 ∧ k.rlog = γ.raft.log⌝ := by
  unfold kvInv
  iintro ⟨#Hi,-⟩
  have HkvM := kvMainN_sub
  iinv Hi with >Hb Hclose
  icases Hb with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro; ipureintro
  exact ⟨Hok.2.2.2.1,Hok.2.2.2.2.2.2.1⟩

/-- Physical logs may contain raft fillers. Requested logs have none, so
removing fillers from the physical prefixes preserves the prefix relation. -/
private theorem requestedPrefix (γ : ServerRaftNames) (A B L M : List EntryModel)
    (ha : srvEqv γ A L) (hb : srvEqv γ B M) (hab : A <+: B) :
    srvRaftLogInv (GF := GF) γ ∗ srvReqLogLb γ L ∗ srvReqLogLb γ M ⊢ |={⊤}=> ⌜L <+: M⌝ := by
  unfold srvRaftLogInv srvReqLogLb
  iintro ⟨⟨#Hi,-⟩,#HL,#HM⟩
  iunfold srvLogInv at Hi
  iinv Hi with ⟨%Lf,%P,%F,%R,>Hcore,Hregs⟩ Hclose
  iunfold srvLogCore at Hcore
  icases Hcore with ⟨Hown,Hlog,HP,HF,HR,Hfr,%Hfacts⟩
  ihave %hl := mono_list_auth_lb_valid γ.raft.log _ Lf L $$ Hlog HL
  ihave %hm := mono_list_auth_lb_valid γ.raft.log _ Lf M $$ Hlog HM
  imod Hclose $$ [Hown Hlog HP HF HR Hfr Hregs] with -
  · inext; iexists Lf,P,F,R
    iunfold srvLogCore; iframe Hown Hlog HP HF HR Hfr Hregs
    ipureintro; exact Hfacts
  imodintro; ipureintro
  have hn (Q : List EntryModel) (h : Q <+: Lf) :
      opsOf (Q.map EntryModel.toLE) = Q.map EntryModel.toLE := by
    apply opsOf_nofill
    intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
    exact Hfacts.2.1 x (h.subset hx)
  apply idx_prefix γ.ai0 L M ha.2.1 hb.2.1
  rw [← hn L hl.2, ← hn M hm.2, ← ha.2.2, ← hb.2.2]
  apply opsOf_prefix
  exact hab.map _

theorem grantObserve_past (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames)
    (hm : ρ.kv.lm = .revocable) (P : List EntryModel) (m : w64 × w64) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ (⌜P = []⌝ ∨ monoListLbOwn ρ.kv.rlog P) ⊢
      grantObserve E ρ (fun _ id => grantPast (mvcc.api.mvccLeases E.γ) ρ.kv P id) m := by
  unfold grantObserve
  iintro ⟨#Hrd,#Hprior⟩
  iexists P
  isplitr
  · icases Hprior with (%he|#HP)
    · ileft; ipureintro; exact he
    iright; iframe HP; ipureintro; exact hm
  iintro !> %id %hf #Hr Hnc
  ihave ⟨%hj,#Hmon⟩ := isServerReadM_journal ρ.kv.au s E ρ.rd hm $$ Hrd
  iunfold isServerReadM at Hrd
  icases Hrd with ⟨%v,#Hv⟩
  iunfold srvReadFieldsAtM at Hv
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hki, -⟩
  iunfold srvKVInvsU at Hki
  icases Hki with ⟨#Hki,-⟩
  iunfold srvKVInvs at Hki
  icases Hki with ⟨#Hkv,-,#Hrl,-,-,-,-,%hrows,#Htie,-⟩
  iunfold srvApi.winTieRes at Htie
  icases Htie with ⟨%γt,-,-,#Hi⟩
  have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by have h : ρ.rd.kv.lm = .revocable := hm; rw [← hrows.1,h]; decide)
  iunfold grantReceipt at Hr
  icases Hr with ⟨%A,#HA,%ha,#Hpub⟩
  isimp only [leasePublished, hlg, ↓reduceIte] at Hpub
  icases Hpub with ⟨%j,#Hids,#Hreceipt⟩
  ihave #Hreceipt := Hreceipt $$ %hj.1
  iunfold lease.leaseIdsAt at Hids
  icases Hids with ⟨%σ,-,#Hj⟩
  ihave #Hlb := lease.lessorAt_lb _ _ _ $$ Hj
  imod grantLogFacts ρ.raft ρ.kv $$ Hkv with %hh
  imod leaseRequested_eqv ρ A hh.1 $$ [$Hrl $Hkv $HA] with ⟨%L,%hl,#HL⟩
  have hg : id ∈ srvGrantLog L := by
    apply appliedTableM_ids_granted ρ.rd hj.2 L
    rw [appliedTableM_true,hj.2,List.nil_append,← hl.2.2.2]
    exact ha.2.2.1
  ihave %hp : ⌜P <+: L⌝ $$ []
  · icases Hprior with (%he|#HP)
    · ipureintro; rw [he]; exact List.nil_prefix
    iunfold srvReqLogLb at HL
    rw [hh.2]
    ihave %hc := mono_list_lb_valid ρ.raft.raft.log P L $$ HP HL
    ipureintro; apply hc.resolve_right
    rintro ⟨R,rfl⟩
    apply hf
    unfold srvGrantLog logRevGrantIds at hg ⊢
    rw [List.filter_append,List.filterMap_append]
    exact List.mem_append_left _ hg
  imodintro; iframe Hnc
  iunfold grantPast; iexists L
  isplitr
  · ipureintro; exact ⟨hp,hg⟩
  iunfold grantListingFloor
  iexists j; iframe Hlb
  iintro !> %n %ids %hjn #Hids
  imod leaseTags.read _ _ _ _ _ _ hjn $$ [$Hmon $Hi $Hreceipt $Hids] with ⟨%B,#HB,-,%hb⟩
  imod leaseRequested_eqv ρ B hh.1 $$ [$Hrl $Hkv $HB] with ⟨%M,%hM,#HM⟩
  imod requestedPrefix ρ.raft A B L M hl.1 hM.1 hb.1 $$ [$Hrl $HL $HM] with %hLM
  imodintro; iexists M
  iunfold srvReqLogLb at HM
  rw [hh.2]
  iframe HM
  ipureintro
  refine ⟨hLM,hM.2.2.1 hm,?_⟩
  rw [← hM.2.2.2]
  have h := hb.2
  rw [hj.2,List.nil_append] at h
  exact h

end Perennial.EtcdGrove.etcdstart
