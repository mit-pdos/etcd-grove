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

private theorem leasePublished_of_user (E : apply.AEnv GF) (T : LeaseTable) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (w : Option lease.LWin) (hn : T.ids.Nodup) :
    lease.lessorUserW (mvcc.api.mvccLeases E.γ) T.ids I w ⊢
      lease.lessorUserW (mvcc.api.mvccLeases E.γ) T.ids I w ∗ leasePublished E T := by
  unfold lease.lessorUserW lease.leaseOwnW lease.leaseClosers
  iintro ⟨⟨Hfrag, %lp, %ga, %cl, %C, %im, #Hp, %hC, Hfield, Hmap, %hI, %hcost, Hclosers,
    %γr, %hs, %Sm, #Hpin, Ha, %hl, Hsm, Hw⟩, Hrd, Hrev⟩
  ihave #Hlb := monoListLbOwn_get γr.1 (1 : Qp).half hs $$ Ha
  isplitl
  · iframe Hfrag Hrd Hrev
    iexists lp, ga, cl, C, im
    iframe Hp Hfield Hmap Hclosers
    isplitr
    · ipureintro; exact hC
    isplitr
    · ipureintro; exact hI
    isplitr
    · ipureintro; exact hcost
    iexists γr, hs, Sm
    iframe Hpin Ha Hsm Hw
    ipureintro; exact hl
  obtain ⟨ttl, hl⟩ := hl
  rw [List.getLast?_eq_getElem?] at hl
  ihave #Hidx := monoListIdxOwn_get (hs.length - 1) _ hl $$ Hlb
  iunfold leasePublished
  split
  · iexists hs.length - 1
    iunfold lease.leaseIdsAt
    iexists (C, I, ttl)
    isplitr
    · ipureintro; exact ⟨hn, hC⟩
    iunfold lease.lessorAt; iexists γr; iframe Hpin Hidx
  · itrivial

theorem srvApplyKVW_leasePublished (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel)
    (hp : γr.raft.pre = []) {k0 : Nat} {Ch : apply.KChan GF} {ua : GoInterface} {x : apply.ApplyKV} :
    srvApplyKVW E Ch ua x ∗ srvRestM E γr k0 A ⊢
      srvApplyKVW E Ch ua x ∗ srvRestM E γr k0 A ∗ leasePublished E (kvLeases γr.kv A) := by
  iintro ⟨Hkv, Hrs⟩
  by_cases hg : E.lg = true
  rotate_left
  · iframe Hkv Hrs; iunfold leasePublished; rw [ite_eq_right hg]; itrivial
  iunfold srvRestM at Hrs
  icases Hrs with ⟨Hrs, Hclaim⟩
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
    · iExactEq Hlt'; rfl
    iexact Hlt
  subst L
  have hn : (appliedTableM γr A).ids.Nodup := by
    unfold appliedTableM kvLeases kvFold
    exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil
  icases leasePublished_of_user E (appliedTableM γr A) _ w hn $$ Huser with ⟨Huser, #Hpub⟩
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
  · iunfold srvRestM; iframe Hclaim
    iapply (srvRestMB_eq_at E γr A).2; iframe Hever
    iunfold srvRestAt; rw [ite_eq_left hg]; iframe Hro Hlt Hga Hreqs
  rw [← he]; iexact Hpub

end Perennial.EtcdGrove
