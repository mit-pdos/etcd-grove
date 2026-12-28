module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCommitRead

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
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


/-- A pre-create backend has no keys and no compaction metadata.
Until New, fractions of the view and compaction rows suffice. No
deletion share is needed to rule out new keys in an empty view. -/
theorem freshView_empty (γB : BNames) (P : BParams) (hbp : mvcc.bridgeParams P)
    (W Pk : IProp GF) (D S : Data) (X : VData) (hD : preCreateB D) (qv qf : Qp) :
    let R := iprop(obsInX γB P W Pk S X ∗ ghostVar γB.view qv (sData P D) ∗
      ghostVar γB.fkd qf (fkVals D))
    R ⊢ ⌜(∀ k, dget S mvcc.keyName k = none) ∧
      dget S go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none ∧
      dget S go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none⌝ ∗ R := by
  intro R
  apply persistent_entails_right
  have hHBk : P.HB go_etcd_io.etcd.server.v3.storage.schema.keyName = false := by
    rw [hbp.2.2.1]; simp
  obtain ⟨_,_,hs,hf,_,hk,_⟩ := (preCreateB_window hD).1
  have hnone : ∀ k, dget D mvcc.keyName k = none := by
    intro k
    rcases hk with h | h <;> simp [dget, h]
  unfold R obsInX viewAtD viewQ thinV fkdOwn
  iintro ⟨⟨-,-,⟨%Lv,⟨Hv,%hthin,-⟩,-⟩,-,-,-,Hf,-⟩,Hvw,Hfk⟩
  ihave %he := ghostVar_agree γB.view _ _ _ _ $$ Hv Hvw
  ihave %heF := ghostVar_agree γB.fkd _ _ _ _ $$ Hf Hfk
  ipureintro
  refine ⟨?_, (congrArg Prod.snd heF).trans hs, (congrArg Prod.fst heF).trans hf⟩
  intro k
  have hS := sData_lookupD P S (go_etcd_io.etcd.server.v3.storage.schema.keyName, k)
  have hD' := sData_lookupD P D (go_etcd_io.etcd.server.v3.storage.schema.keyName, k)
  simp only [hHBk, Bool.false_eq_true, ↓reduceIte] at hS hD'
  cases hs' : dget S mvcc.keyName k with
  | none => rfl
  | some v =>
    have hl : (sData P S).lookup (go_etcd_io.etcd.server.v3.storage.schema.keyName, k) = some v :=
      hS.trans hs'
    have hr := hthin _ _ hl
    rw [he, hD'] at hr
    exact hr.symm.trans (hnone k)

/-- The fresh marker still records the two zero fields and absence of
the lease claim while a fraction of the unpublished slot is held. -/
theorem freshHeld_unpublished (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys)
    (P : BParams) (lw : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (γB : BNames) (hP : ciKeys P) (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (W : IProp GF) (S : Data) (X : VData) (q : Qp) :
    let Pkh := incomingHeld (freshRtMeta cl none lw) γ π P lw Ir Q γB
    let R := iprop(obsInX γB P W Pkh S X ∗ dghostVar lw (DFrac.own q) (none : Option SrvLate))
    R ⊢ ⌜freshMetaZero S⌝ ∗ R := by
  intro Pkh R
  apply persistent_entails_right
  unfold R Pkh obsInX incomingHeld heldClaimRow batchLockInv freshRtMeta
  iintro ⟨⟨-,⟨%m,-,⟨⟨⟨%D,Hk,-,-,-,-,#Hm⟩,-⟩,-⟩,-⟩,-,-,Hh,-⟩,Hun⟩
  iunfold hkOwn at Hh Hk
  ihave %he := ghostVar_agree γB.hkd _ _ _ _ $$ Hk Hh
  ihave #HmS := freshMetaMarker_move lw P hP hc D S he $$ Hm
  iunfold freshMetaMarker at HmS
  icases HmS with (%hz | #Hpub)
  · ipureintro; exact hz
  iunfold latePublished at Hpub
  icases Hpub with ⟨%nm,#Hp⟩
  iunfold latePub at Hp
  ihave %hbad := dghostVar_agree lw (none : Option SrvLate) _ (some nm) _ $$ Hun Hp
  cases hbad

/-- Before New, the hook at zero gives either a strict empty-prefix
image or exactly the remaining rest rows of the boot window. -/
theorem freshHeld_beforeNew (hfresh : mvccImage_fresh.law (GF := GF))
    (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (γr : ReadNames) (k0 : Nat)
    (hz : γr.raft.ai0 = W64 0) (hlog : γr.kv.log0 = [[], []])
    (P : BParams) (lw : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (γB : BNames) (hP : ciKeys P) (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true) (hbp : mvcc.bridgeParams P)
    -- (#102 item 11 stage 2, 2026-12-22) the parameters check the stored storage version
    (hV : P.VK = true) (hsvP : ∀ S, hvWfD P S → mvcc.svKeyOk S)
    (W : IProp GF) (D S : Data) (X : VData) (hD : preCreateB D) (q qv qf : Qp) :
    let Pkh := incomingHeld (freshRtMeta cl none lw) γ π P lw Ir Q γB
    let R := iprop(obsInX γB P W Pkh S X ∗ dghostVar lw (DFrac.own q) (none : Option SrvLate) ∗
      ghostVar γB.view qv (sData P D) ∗ ghostVar γB.fkd qf (fkVals D))
    srvRLogLb γr.raft [] ∗ srvHk γr k0 (uint.nat π.m0.1) P S ∗ R ==∗
      R ∗ (hkSavedRows γr k0 S ∨ ⌜bootWin S⌝) := by
  intro Pkh R
  unfold R
  iintro ⟨#HL,#Hhk,Ho,Hun,Hvw,Hfk⟩
  icases freshHeld_unpublished cl γ π P lw Ir Q γB hP hc W S X q $$ [$Ho $Hun] with
    ⟨%hzero,Ho,Hun⟩
  ihave %hwf := backend.obsInX_hvWf γB P W Pkh S X hV $$ Ho
  have hsv := hsvP S hwf
  icases freshView_empty γB P hbp W Pkh D S X hD qv qf $$ [$Ho $Hvw $Hfk] with
    ⟨%hkeys,Ho,Hvw,Hfk⟩
  obtain ⟨hk,hs,hf⟩ := hkeys
  have hi : metaIdx S = W64 0 := metaIdx_of_metaIs hzero.1
  have ht : metaTermOf S = W64 0 := by unfold metaTermOf; rw [hzero.1.2]; rfl
  ihave %hr := srvHk_rest_saved γr k0 (uint.nat π.m0.1) P S [] hp hz (by rw [hi]; rfl)
    $$ [$Hhk $HL]
  rcases hr with hI | ⟨_,_,_,hw⟩
  · imod hfresh S hk hs hf with Hmv
    imodintro; iframe Ho Hun Hvw Hfk
    ileft; iunfold hkSavedRows
    isplitl
    · iexists ([] : List EntryModel), false
      have hm : kvModel γr.kv [] = mvccStart.log := hlog
      have hr : crevOf γr.kv [] = mvccStart.crev := rfl
      rw [hm,hr]
      iframe HL Hmv
      ipureintro
      refine ⟨by rw [hi]; rfl, fun _ => hI, ?_, ⟨MvccReachable.start, by decide⟩, ?_⟩
      · rw [hi,ht]; exact hzero.1
      · exact ⟨by rw [hzero.2]; rfl, hsv⟩
    · ileft; ipureintro; exact hi
  · imodintro; iframe Ho Hun Hvw Hfk
    iright; ipureintro
    refine ⟨hi,hzero.2,hs,hf,hw,?_,hzero.1,hsv⟩
    cases he : S.lookup mvcc.keyName with
    | none => exact Or.inl rfl
    | some bk =>
      right; congr 1
      apply GMap.ext
      intro k
      have hv := hk k
      simp [dget, he] at hv
      simp [hv]

end Perennial.EtcdGrove.etcd_dist.Skel
