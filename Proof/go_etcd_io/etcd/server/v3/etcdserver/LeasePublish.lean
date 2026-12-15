/- A waiter receives a persistent observation of the local lessor at the
entry's post-state, before another entry can change that table. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn

@[expose] public section
set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem leaseOwnW_lendLast (γl : GName) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (w : Option lease.LWin) :
    lease.leaseOwnW (GF := GF) γl L I w ⊢
      ∃ (lr : lease.LessorRdNames) (hs : List lease.LSnap) (σ : lease.LSnap) (n : Nat),
        ⌜n + 1 = hs.length ∧ hs[n]? = some σ ∧ ∀ id, id ∈ L ↔ (σ.1.lookup id).isSome⌝ ∗
        lease.lessorPinR γl lr ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ∗
        (monoListAuthOwn lr.1 (1 : Qp).half hs -∗ lease.leaseOwnW γl L I w) := by
  unfold lease.leaseOwnW lease.leaseClosers
  iintro ⟨Hfrag, %lp, %ga, %cl, %C, %im, #Hp, %hC, Hfield, Hmap, %hI, %hcost, Hclosers,
    %lr, %hs, %Sm, #Hpin, Ha, %hl, Hsm, Hw⟩
  have ⟨ttl, hlast⟩ := hl
  have hn : hs.length - 1 + 1 = hs.length := by
    cases hs with
    | nil => simp at hlast
    | cons => simp
  rw [List.getLast?_eq_getElem?] at hlast
  iexists lr, hs, (C,I,ttl), hs.length - 1
  iframe Hpin Ha
  isplitr
  · ipureintro; exact ⟨hn, hlast, hC⟩
  iintro Ha
  iframe Hfrag
  iexists lp, ga, cl, C, im
  iframe Hp Hfield Hmap Hclosers
  isplitr
  · ipureintro; exact hC
  isplitr
  · ipureintro; exact hI
  isplitr
  · ipureintro; exact hcost
  iexists lr, hs, Sm
  iframe Hpin Ha Hsm Hw
  ipureintro; exact hl

private theorem leasePublished_of_user (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (w : Option lease.LWin) (hn : (appliedTableM r A).ids.Nodup) :
    lease.lessorUserW (mvcc.api.mvccLeases E.γ) (appliedTableM r A).ids I w ∗
      srvTag E r A ∗ srvRLogLb r.raft A ⊢
      |={⊤}=> lease.lessorUserW (mvcc.api.mvccLeases E.γ) (appliedTableM r A).ids I w ∗
        srvTag E r A ∗ leasePublished E (appliedTableM r A) A := by
  unfold lease.lessorUserW
  iintro ⟨⟨Hu,Hrd,Hrev⟩,Ht,#HA⟩
  icases leaseOwnW_lendLast _ _ _ _ $$ Hu with ⟨%lr,%hs,%σ,%n,%hl,#Hpin,Ha,Hret⟩
  ihave #Hlb := monoListLbOwn_get lr.1 (1 : Qp).half hs $$ Ha
  ihave #Hidx := monoListIdxOwn_get n _ hl.2.1 $$ Hlb
  ihave Hpub : iprop(|={⊤}=> srvTag E r A ∗ monoListAuthOwn lr.1 (1 : Qp).half hs ∗
      □ (⌜E.lpRow ≠ none ∨ E.rawTag ≠ none⌝ -∗ leaseTags.receipt (mvcc.api.mvccLeases E.γ) n A)) $$ [Ht Ha]
  · iunfold srvTag at Ht
    iunfold srvTag
    by_cases h : E.lpRow ≠ none ∨ E.rawTag ≠ none
    rotate_left
    · imodintro; iframe Ht Ha; iintro !> %h'; contradiction
    rw [ite_eq_left h]
    icases Ht with ⟨Hw,#Hi,Hp⟩
    imod leaseTags.publish _ r A n σ hl.2.2 lr hs hl.1 hl.2.1 $$ [Hw HA Hi Hpin Ha] with ⟨Hw,Ha,#Hrec⟩
    · iframe Hw HA Hi Hpin Ha
    imodintro; iframe Hw Hi Ha Hp; iintro !> -; iexact Hrec
  imod Hpub with ⟨Ht,Ha,#Hrec⟩
  imodintro; iframe Hrd Hrev Ht
  isplitl
  · iapply Hret; iexact Ha
  iunfold leasePublished
  split
  · iexists n; iframe Hrec
    iunfold lease.leaseIdsAt
    iexists σ
    isplitr
    · ipureintro; exact ⟨hn, hl.2.2⟩
    iunfold lease.lessorAt; iexists lr; iframe Hpin Hidx
  · itrivial

theorem srvApplyKVW_leasePublished (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (hp : γr.raft.pre = []) {k0 : Nat} {Ch : apply.KChan GF} {ua : GoInterface} {x : apply.ApplyKV} :
    srvApplyKVW E Ch ua x ∗ srvRestM E γr k0 A ∗ srvRLogLb γr.raft A ⊢
      |={⊤}=> srvApplyKVW E Ch ua x ∗ srvRestM E γr k0 A ∗ leasePublished E (kvLeases γr.kv A) A := by
  iintro ⟨Hkv, Hrs, #HA⟩
  by_cases hg : E.lg = true
  rotate_left
  · imodintro; iframe Hkv Hrs; iunfold leasePublished; rw [ite_eq_right hg]; itrivial
  iunfold srvRestM at Hrs
  icases Hrs with ⟨Hrs, Hclaim, Htag⟩
  icases (srvRestMB_eq_at E γr A).1 $$ Hrs with ⟨Hrs, Hever⟩
  iunfold srvRestAt at Hrs
  rw [ite_eq_left hg]
  icases Hrs with ⟨Hro, Hlt, Hga, Hreqs⟩
  iunfold srvApplyKVW at Hkv
  icases Hkv with ⟨%w, %hw, Hkv⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %hP, Ho, Hk, Hc⟩
  iunfold apply.kvOwn at Hk
  icases Hk with ⟨Hst, Hbk, Hlive, Hrd⟩
  iunfold apply.leasesLive at Hlive
  icases Hlive with ⟨%L, Hknown, Huser, Hlt', Hwt⟩
  have he : appliedTableM γr A = kvLeases γr.kv A := by simp [appliedTableM, hp]
  ihave %hL : ⌜L = (appliedTableM γr A).ids⌝ $$ [Hlt Hlt']
  · iapply apply.ltHalf_agree E _ _ hg
    isplitl [Hlt']
    · iunfold apply.liveHalf at Hlt'; icases Hlt' with ⟨Hlt',-⟩; iExactEq Hlt'; rfl
    iexact Hlt
  subst L
  have hn : (appliedTableM γr A).ids.Nodup := by
    unfold appliedTableM kvLeases kvFold
    exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
  imod leasePublished_of_user E γr A _ w hn $$ [Huser Htag HA] with ⟨Huser, Htag, #Hpub⟩
  · iframe Huser Htag HA
  imodintro
  isplitl [Ho Hst Hbk Hknown Huser Hlt' Hwt Hrd Hc]
  · iunfold srvApplyKVW; iexists w
    isplitr
    · ipureintro; exact hw
    iunfold apply.applyKV; iexists p; iframe Ho Hc
    isplitr
    · ipureintro; exact hP
    iunfold apply.kvOwn; iframe Hst Hbk Hrd
    iunfold apply.leasesLive; iexists (appliedTableM γr A).ids; iframe Hknown Huser Hlt' Hwt
  isplitl
  · iunfold srvRestM; iframe Hclaim Htag
    iapply (srvRestMB_eq_at E γr A).2; iframe Hever
    iunfold srvRestAt; rw [ite_eq_left hg]; iframe Hro Hlt Hga Hreqs
  rw [← he]; iexact Hpub

end Perennial.EtcdGrove
