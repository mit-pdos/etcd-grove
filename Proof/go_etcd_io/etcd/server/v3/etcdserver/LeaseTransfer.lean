/- Lend the journal to a single ordinary entry. Only the physical update
to the post-entry ids can consume it. Reopen the gate with the same
half of the live set the rest resource carries. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePublish

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

private theorem applyKV_lend_gate (E : apply.AEnv GF) (wn : Option lease.LWin)
    {Ch : apply.KChan GF} {ua : GoInterface} {x : apply.ApplyKV} (T : List w64) (hg : E.lg = true) :
    apply.applyKV { E with win := wn } Ch ua x ∗ apply.ltHalf E T ⊢
      apply.ltHalf E T ∗ apply.domainGateAt E T ∗
      (apply.domainGateAt E T -∗ apply.applyKV { E with win := wn } Ch ua x) := by
  unfold apply.applyKV apply.kvOwn apply.leasesLive apply.liveHalf
  iintro ⟨⟨%p,%hp,Ho,⟨Hst,Hbk,⟨%L,Hknown,Huser,⟨Hlt,Hg⟩,Hwt⟩,Hrd⟩,Hc⟩,Ht⟩
  ihave %he : ⌜L = T⌝ $$ [Hlt Ht]
  · iapply apply.ltHalf_agree E L T hg
    iframe Ht; iExactEq Hlt; rfl
  subst L
  iframe Ht
  isplitl [Hg]
  · iExactEq Hg; rfl
  iintro Hg
  iexists p
  iframe Ho Hst Hbk Hrd Hc
  isplitr
  · ipureintro; exact hp
  iexists T
  iframe Hknown Huser Hlt Hwt
  iExactEq Hg; rfl

def takeTag (E : apply.AEnv GF) (r : ReadNames) (B : List EntryModel) : IProp GF :=
  iprop(apply.domainGateAt E (appliedTableM r B).ids ={⊤}=∗
    apply.domainGateAt E (appliedTableM r B).ids ∗ srvTag E r B)

theorem applyKV_lendTag (E : apply.AEnv GF) (r : ReadNames) (A B : List EntryModel)
    (wn : Option lease.LWin) {Ch : apply.KChan GF} {ua : GoInterface} {x : apply.ApplyKV}
    (hg : E.lg = true) :
    apply.applyKV { E with win := wn } Ch ua x ∗ apply.ltHalf E (srvIds E (appliedTableM r A).ids) ∗
      srvTag E r B ∗ srvRLogLb r.raft B ⊢
    |={⊤}=> apply.applyKV { E with win := wn } Ch ua x ∗ apply.ltHalf E (srvIds E (appliedTableM r A).ids) ∗
      apply.domainTransfer E (appliedTableM r A).ids (appliedTableM r B).ids
        ((appliedTableM r B).ids ≠ (appliedTableM r A).ids) ∗ takeTag E r B := by
  rw [srvIds_lg E _ hg]
  unfold takeTag
  iintro ⟨Hkv,Ht,Htag,#HB⟩
  iunfold apply.domainTransfer
  by_cases ht : E.rawTag = none
  · simp only [ht]
    imodintro; iframe Hkv Ht
    isplitr
    · itrivial
    iintro H; imodintro; iframe H Htag
  · obtain ⟨⟨δ,W⟩,ht⟩ := Option.ne_none_iff_exists'.mp ht
    have h : E.lpRow ≠ none ∨ E.rawTag ≠ none := .inr (by simp [ht])
    isimp only [srvTag,ite_eq_left h] at Htag
    isimp only [rawPermit,ht] at Htag
    icases Htag with ⟨Hw,#Hi,⟨%hw,Hp⟩⟩
    obtain ⟨rfl,hm⟩ := hw
    icases applyKV_lend_gate E wn _ hg $$ [$Hkv $Ht] with ⟨Ht,Hg,Hback⟩
    isimp only [apply.domainGateAt,ht] at Hg Hback
    imod leaseTags.arm δ (mvcc.api.mvccLeases E.γ)
        (leaseTags.writer (mvcc.api.mvccLeases E.γ) r)
        (appliedTableM r A).ids (appliedTableM r B).ids B
        ((appliedTableM r B).ids ≠ (appliedTableM r A).ids) $$ [Hp Hg Hw] with ⟨Hg,Hstep,Htake⟩
    · iframe Hp Hg Hw
      iintro - Hw
      iapply leaseTags.write (mvcc.api.mvccLeases E.γ) r B (appliedTableM r B).ids (fun _ => Iff.rfl); iframe Hw HB
    imodintro
    simp only [srvTag,ite_eq_left h]
    simp only [rawPermit,apply.domainGateAt,ht]
    iframe Ht Hstep
    isplitl [Hg Hback]
    · iapply Hback; iexact Hg
    iintro Hg
    imod Htake $$ %(appliedTableM r B).ids %Iff.rfl Hg with ⟨Hg,Hp,Hw⟩
    imodintro; iframe Hg Hw Hi Hp
    ipureintro; exact ⟨trivial,hm⟩

theorem srvApplyKVW_takeTag (E : apply.AEnv GF) (r : ReadNames) (B : List EntryModel)
    {k0 : Nat} {Ch : apply.KChan GF} {ua : GoInterface} {x : apply.ApplyKV} (hg : E.lg = true) :
    srvApplyKVW E Ch ua x ∗ srvRestMB E r k0 B ∗ takeTag E r B ⊢
    |={⊤}=> srvApplyKVW E Ch ua x ∗ srvRestMB E r k0 B ∗ srvTag E r B := by
  unfold srvApplyKVW takeTag
  iintro ⟨⟨%wn,%hw,Hkv⟩,Hrs,Htake⟩
  icases (srvRestMB_eq_at E r B).1 $$ Hrs with ⟨Hrs,Hever⟩
  iunfold srvRestAt at Hrs
  rw [ite_eq_left hg]
  icases Hrs with ⟨Hro,Ht,Hga,Hreqs⟩
  icases applyKV_lend_gate E wn _ hg $$ [$Hkv $Ht] with ⟨Ht,Hg,Hback⟩
  imod Htake $$ Hg with ⟨Hg,Htag⟩
  imodintro; iframe Htag
  isplitl [Hg Hback]
  · iexists wn
    isplitr
    · ipureintro; exact hw
    iapply Hback; iexact Hg
  iapply (srvRestMB_eq_at E r B).2; iframe Hever
  iunfold srvRestAt; rw [ite_eq_left hg]; iframe Hro Ht Hga Hreqs

theorem domainTransfer_for (E : apply.AEnv GF) (T L L' : List w64) (ok : Prop)
    (he : ok → L = L') (hne : ok → L' ≠ T) :
    apply.domainTransfer E T L (L ≠ T) ⊢ apply.domainTransfer E T L' ok := by
  unfold apply.domainTransfer
  cases E.rawTag with
  | none => iintro H; iexact H
  | some p =>
    obtain ⟨δ,W⟩ := p
    iintro H %hok
    rw [← he hok]
    iapply H; ipureintro; rw [he hok]; exact hne hok

end Perennial.EtcdGrove
