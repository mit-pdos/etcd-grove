module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshPhaseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshStage
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 7100000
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

/-- The initial image is valid even if the last bucket completion
and the phase exchange are separated by a timer commit. -/
private theorem freshStage_window (hfresh : mvccImage_fresh.law (GF := GF))
    (γr : ReadNames) (k0 i n : Nat) (ls lw gr : GName) (P : BParams) (S : Data)
    (hp : ∀ b ∈ mvcc.restBuckets, P.RB b = true)
    (hz : γr.raft.ai0 = W64 0) (hlog : γr.kv.log0 = [[], []]) :
    (⌜n < 3⌝ ∨ freshRestHot (GF := GF) gr) ∗ srvRLogLb γr.raft [] ∗ srvHk γr k0 i P S ∗
      freshRestPr γr k0 ls lw gr (rbData P S) ∗ (hkSavedRows γr k0 S ∨ ⌜bootWin S⌝) ==∗
    freshRestPr γr k0 ls lw gr (rbData P S) ∗
      (hkSavedRows γr k0 S ∨ ⌜n < 3 ∧ bootWin S⌝) := by
  iintro ⟨Hstage,#HL,#Hhk,Hpr,(Hsaved | %hw)⟩
  · imodintro; iframe Hpr; ileft; iexact Hsaved
  icases Hstage with (%hn | #Hhot)
  · imodintro; iframe Hpr; iright; ipureintro; exact ⟨hn,hw⟩
  obtain ⟨hi,hcl,hs,hf,_,hk,hmeta,hsv⟩ := hw
  have hnone : ∀ k, dget S mvcc.keyName k = none := by
    intro k
    rcases hk with h | h <;> simp [dget, h]
  have ht : metaTermOf S = W64 0 := by unfold metaTermOf; rw [hmeta.2]; rfl
  icases freshRestPr_zero γr k0 i ls lw gr P S hp hz $$ [$Hhot $Hpr $Hhk] with ⟨Hpr,%hzero⟩
  imod hfresh S hnone hs hf with Hmv
  imodintro; iframe Hpr
  ileft; iunfold hkSavedRows
  isplitl
  · iexists ([] : List EntryModel), false
    have hm : kvModel γr.kv [] = mvccStart.log := hlog
    have hr : crevOf γr.kv [] = mvccStart.crev := rfl
    rw [hm,hr]
    iframe HL Hmv
    ipureintro
    refine ⟨by rw [hi]; rfl, fun _ => hzero (by rw [hi]; rfl), ?_, ⟨MvccReachable.start, by decide⟩, ?_⟩
    · rw [hi,ht]; exact hmeta
    · exact ⟨by rw [hcl]; rfl, hsv⟩
  · ileft; ipureintro; exact hi

/-- During New the timer has direct access to the initial MVCC state.
The unpublished slot still excludes any nonzero saved metadata. -/
private theorem freshHeld_pending (γr : ReadNames) (k0 : Nat)
    (γ : ApplyNames) (π : ApplyPhys) (d : mvcc.KBReal) (lw : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hP : ciKeys d.P) (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true)
    (hz : γr.raft.ai0 = W64 0) (hlog : γr.kv.log0 = [[], []])
    (γm : MvccName) (r : GName) (S : Data) (X : VData) (E : CoPset) (hM : ↑mvccN ⊆ E) :
    let Pkh := incomingHeld (freshRtMeta γr.raft.raft.cl none lw) γ π d.P lw Ir Q d.γB
    let R := iprop(obsInX d.γB d.P (mvccW d.gx) Pkh S X ∗
      dghostVar lw (DFrac.own (1 : Qp).half.half) (none : Option SrvLate) ∗
      TimerSlot.live r ∗ mvccState γm mvccStart)
    □ TimerSlot.readRule γm d r ∗ srvRLogLb γr.raft [] ∗ srvHk γr k0 (uint.nat π.m0.1) d.P S ∗ R
      ={E}=∗ R ∗ (hkSavedRows γr k0 S ∨ ⌜bootWin S⌝) := by
  intro Pkh R
  unfold R
  iintro ⟨#Hread,#HL,#Hhk,Ho,Hun,Hlive,Hst⟩
  icases freshHeld_unpublished γr.raft.raft.cl γ π d.P lw Ir Q d.γB hP hc (mvccW d.gx) S X
    (1 : Qp).half.half $$ [$Ho $Hun] with ⟨%hzero,Ho,Hun⟩
  -- (#102 item 11 stage 2) the stored storage version's bound, from the backend
  ihave %hsvS := obsInX_svKeyOk d _ _ S X $$ Ho
  iunfold TimerSlot.readRule at Hread
  imod Hread $$ %mvccStart %Pkh %S %X %E %hM [$Hlive $Hst $Ho] with
    ⟨⟨%u,#Hmv⟩,Hlive,Hst,Ho⟩
  imodintro; iframe Ho Hun Hlive Hst
  have hi : metaIdx S = W64 0 := metaIdx_of_metaIs hzero.1
  have ht' : metaTermOf S = W64 0 := by unfold metaTermOf; rw [hzero.1.2]; rfl
  ihave %hr := srvHk_rest_saved γr k0 (uint.nat π.m0.1) d.P S [] hp hz (by rw [hi]; rfl)
    $$ [$Hhk $HL]
  rcases hr with hI | ⟨_,_,_,hw⟩
  · ileft; iunfold hkSavedRows
    isplitr
    · iexists ([] : List EntryModel), u
      have hmod : kvModel γr.kv [] = mvccStart.log := hlog
      have hr : crevOf γr.kv [] = mvccStart.crev := rfl
      rw [hmod,hr]
      iframe HL Hmv
      ipureintro
      refine ⟨by rw [hi]; rfl, fun _ => hI, ?_, ⟨MvccReachable.start, by decide⟩, ?_⟩
      · rw [hi,ht']; exact hzero.1
      · exact ⟨by rw [hzero.2]; rfl, hsvS⟩
    · ileft; ipureintro; exact hi
  · ihave %himg := mvccImage_imageOk S mvccStart.log mvccStart.crev u $$ Hmv
    obtain ⟨hk,hs,hf⟩ := mvccImageOk_start S u himg
    iright; ipureintro
    refine ⟨hi,hzero.2,hs,hf,hw,?_,hzero.1,hsvS⟩
    cases he : S.lookup mvcc.keyName with
    | none => exact Or.inl rfl
    | some bk =>
      right; congr 1
      apply GMap.ext
      intro k
      have hv := hk k
      simp [dget, he] at hv
      simp [hv]

/-- A timer can observe every intermediate phase of a fresh open. All
linear resources go back into the same phase before returning the rows. -/
theorem freshReleasedReadStaged_of_state (Hp : mvcc.api.persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) (hfresh : mvccImage_fresh.law (GF := GF))
    (γr : ReadNames) (k0 : Nat) (lw γil γb gr ρ g : GName)
    (d : mvcc.KBReal) (γ : ApplyNames) (π : ApplyPhys) (γs : KVSNames)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (path : GoString) (hns : d.γB.db.ns = dbNs path)
    (hP : ciKeys d.P) (hbp : mvcc.bridgeParams d.P)
    (hc : d.P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (hp : ∀ b ∈ mvcc.restBuckets, d.P.RB b = true)
    (hz : γr.raft.ai0 = W64 0) (hlog : γr.kv.log0 = [[], []]) (D : Data) (hD : preCreateB D) :
    let α := γ.withPh (futPhys π d.γB)
    let cl := γr.raft.raft.cl
    let T := freshRtMeta (GF := GF) cl none lw
    let TM := heldClaimRow T lw Ir Q α α.ph d.γB d.P iprop(True) (fun _ => iprop(True))
    let L := freshPhaseShares (GF := GF) π d D γs lw
    let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
    freshPhaseState incomingN g L F ∗ srvRaftLogInv γr.raft ∗ srvRLogLb γr.raft [] ⊢
    freshReleasedReadStaged γr k0 lw γil γb gr ρ α d.γB d.P (mvccW d.gx) TM := by
  intro α cl T TM L F
  haveI : ∀ kv γm on ns, Persistent (kvStoreInv (GF := GF) kv γm γr on ns) := by
    intro kv γm on ns
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp _ _ _ _ _
  obtain ⟨hN,hT,hK,hM⟩ := incomingRead_masks d path hns
  let E : CoPset := (((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN) ∖ ↑incomingN
  have hMV : ↑mvccN ⊆ E := by
    intro p h
    exact (Iris.Std.LawfulSet.mem_diff.1 (Iris.Std.LawfulSet.mem_diff.1 (hM p h)).1).1
  unfold freshPhaseState freshReleasedReadStaged
  iintro ⟨#Hi,#Hlog,#HA⟩ !> %n %s %mi %w %S %X Hlc - #Hstage - #Hhk Hrows
  imod inv_acc hN $$ Hi with ⟨Hb,Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hb with ⟨%i,Hg,Hl,Hf⟩
  ihave Hback : iprop(L i ∗ F i ={(((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN) ∖ ↑incomingN,
      ((⊤ ∖ ↑d.γB.db.ns) ∖ ↑cmtN) ∖ ↑applyN}=∗ True) $$ [Hclose Hg]
  · iintro H
    imod Hclose $$ [Hg H] with -
    · inext; iexists i; iframe Hg H
    imodintro; itrivial
  let q := (1 : Qp).half.half
  ihave #Hhook : srvHk γr k0 (uint.nat π.m0.1) d.P S $$ []
  · iExactEq Hhk; rfl
  cases i
  case unopened =>
    icases Hrows with ⟨HC,-,Ho,-⟩
    iunfold obsInX at Ho
    icases Ho with ⟨-,Hb,-⟩
    iexfalso
    iapply incomingHeld_beforeSwap α TM s mi w $$ [$Hb $HC Hl]
    iExactEq Hl; rfl
  case installed =>
    isimp only [L, freshPhaseShares] at Hl
    icases Hl with ⟨Hun,Hpre⟩
    iunfold mvcc.preNewImageWit at Hpre
    icases Hpre with ⟨Hvw,Hdl,Hfk⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr,Ha⟩
    imod freshHeld_beforeNew hfresh cl γ π γr k0 hz hlog d.P lw Ir Q d.γB hP hc hp hbp
      rfl (fun _ h => svKeyOk_of_hvWfD d h)
      (mvccW d.gx) D S X hD q q q $$ [$HA $Hhook Ho $Hun $Hvw $Hfk] with
      ⟨⟨Ho,Hun,Hvw,Hfk⟩,Hsaved⟩
    · iExactEq Ho; rfl
    imod Hback $$ [Hun Hvw Hdl Hfk Hf] with -
    · iframe Hf; simp only [L, freshPhaseShares]; iframe Hun
      iunfold mvcc.preNewImageWit; iframe Hvw Hdl Hfk
    imod freshStage_window hfresh γr k0 (uint.nat α.ph.m0.1) n α.ph.ls lw gr d.P S hp hz hlog
      $$ [$Hstage $HA $Hhk $Hpr $Hsaved] with ⟨Hpr,Hsaved⟩
    imodintro
    isplitl [HC HL Ho Hpr Ha]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr Ha; iExactEq Ho; rfl
    iright; iright; iexact Hsaved
  case pending γm r =>
    isimp only [L, freshPhaseShares] at Hl
    isimp only [F, freshPhasePermission] at Hf
    ihave #Hread := Hf
    icases Hl with ⟨Hun,Hlive,Hst⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr,Ha⟩
    imod freshHeld_pending γr k0 γ π d lw Ir Q hP hc hp hz hlog γm r S X E hMV
      $$ [$Hread $HA $Hhook Ho $Hun $Hlive $Hst] with ⟨⟨Ho,Hun,Hlive,Hst⟩,Hsaved⟩
    · iExactEq Ho; rfl
    imod Hback $$ [Hun Hlive Hst] with -
    · isplitl
      · simp only [L, freshPhaseShares]; iframe Hun Hlive Hst
      simp only [F, freshPhasePermission]; imodintro; iexact Hread
    imod freshStage_window hfresh γr k0 (uint.nat α.ph.m0.1) n α.ph.ls lw gr d.P S hp hz hlog
      $$ [$Hstage $HA $Hhk $Hpr $Hsaved] with ⟨Hpr,Hsaved⟩
    imodintro
    isplitl [HC HL Ho Hpr Ha]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr Ha; iExactEq Ho; rfl
    iright; iright; iexact Hsaved
  case restored =>
    isimp only [L, freshPhaseShares] at Hl
    isimp only [F, freshPhasePermission] at Hf
    ihave #Hperm := Hf
    icases Hperm with ⟨%kv,%γm,%on,#Hkv,#Htimer⟩
    icases Hl with ⟨Hun,Hst,Hcr⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr,Ha⟩
    imod freshHeld_afterNew Hp Hr _ hT hK hM kv γm γr on γs d ρ cl γ π k0 hz hlog lw Ir Q
      hP hc hp S X none q q q $$ [$Hkv $Htimer $HA $Hhook Ho $Hun $Hst $Hcr]
      with ⟨⟨Ho,Hun,Hst,Hcr⟩,Hsaved⟩
    · iExactEq Ho; rfl
    imod Hback $$ [Hun Hst Hcr] with -
    · isplitl
      · simp only [L, freshPhaseShares]; iframe Hun Hst Hcr
      simp only [F, freshPhasePermission]; imodintro; iexists kv,γm,on; iframe Hkv Htimer
    icases Hsaved with (#Hret | Hsaved)
    · imodintro
      isplitl
      · isplitl [HC]; · iExactEq HC; rfl
        iframe HL Hpr Ha; iExactEq Ho; rfl
      iright; ileft; iexact Hret
    imod freshStage_window hfresh γr k0 (uint.nat α.ph.m0.1) n α.ph.ls lw gr d.P S hp hz hlog
      $$ [$Hstage $HA $Hhk $Hpr $Hsaved] with ⟨Hpr,Hsaved⟩
    imodintro
    isplitl [HC HL Ho Hpr Ha]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr Ha; iExactEq Ho; rfl
    iright; iright; iexact Hsaved
  case linked =>
    isimp only [F, freshPhasePermission] at Hf
    ihave #Hperm := Hf
    icases Hperm with ⟨%kv,%γm,%on,%nm,%hnm,#Hkv,#Htimer,#Hpub,#Hhot⟩
    icases Hrows with ⟨HC,HL,Ho,Hpr,Ha⟩
    imod freshHeld_published Hp Hr _ hT hK hM kv γm γr on nm hnm.1 hnm.2 gr d ρ γ π Ir Q
      hP hc S X s mi w lw γil k0 hz hp $$ [$Hkv $Htimer $Hlog $Hpub Hl $Hhot $Hhook HC HL Ho Hpr]
      with ⟨Hl,⟨HC,HL,Ho,Hpr⟩,Hres⟩
    · isplitl [Hl]; · iExactEq Hl; rfl
      isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr; iExactEq Ho; rfl
    imod Hback $$ [Hl] with -
    · isplitl; · iExactEq Hl; rfl
      simp only [F, freshPhasePermission]; imodintro; iexists kv,γm,on,nm
      iframe Hkv Htimer Hpub Hhot; ipureintro; exact hnm
    imodintro
    isplitl [HC HL Ho Hpr Ha]
    · isplitl [HC]; · iExactEq HC; rfl
      iframe HL Hpr Ha; iExactEq Ho; rfl
    icases Hres with (Hdead | Hret | Hsaved)
    · ileft; iexact Hdead
    · iright; ileft; iexact Hret
    · iright; iright; ileft; iexact Hsaved
  case retired =>
    isimp only [F, freshPhasePermission] at Hf
    ihave #Hret := Hf
    imod Hback $$ [Hl] with -
    · iframe Hl; iExactEq Hret; rfl
    imodintro; iframe Hrows; iright; ileft; iexact Hret

/-- At New the MVCC names are chosen inside the exchange. Keep the
phase half until the client receives them from newStoreHandoff. -/
theorem freshPhaseState_handoff (γr : ReadNames) (π : ApplyPhys) (d : mvcc.KBReal)
    (D : Data) (γs : KVSNames) (lw gr ρ g : GName) :
    let L := freshPhaseShares (GF := GF) π d D γs lw
    let F := freshPhasePermission (GF := GF) γr d ρ γs lw gr
    freshPhaseState incomingN g L F ∗ ghostVar g (1 : Qp).half FreshPhase.installed ⊢
      newStoreHandoff d D mvccStart.log mvccStart.crev (⊤ ∖ ↑incomingN)
        (fun γm r => ghostVar g (1 : Qp).half (FreshPhase.pending γm r)) := by
  intro L F
  unfold freshPhaseState newStoreHandoff
  iintro ⟨#Hi,Hg⟩
  imod inv_acc (show (↑incomingN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hi with ⟨Hb,Hclose⟩
  imod later_exists_except0 $$ Hb with ⟨%i,Hb⟩
  icases Hb with ⟨>Hi',Hl,-⟩
  ihave %he := ghostVar_agree g _ _ _ _ $$ Hg Hi'
  subst i
  imod Hl with Hl
  isimp only [L,freshPhaseShares] at Hl
  icases Hl with ⟨Hun,Hpre⟩
  imodintro; iframe Hpre
  iintro %γm %r ⟨#Hread,Hlive,Hst⟩
  imod ghostVar_update_halves (FreshPhase.pending γm r) g _ _ $$ Hg Hi' with ⟨Hg,Hi'⟩
  imod Hclose $$ [Hi' Hun Hlive Hst] with -
  · inext; iexists FreshPhase.pending γm r; iframe Hi'
    simp only [L,F,freshPhaseShares,freshPhasePermission]
    isplitl
    · iframe Hun Hlive; iExactEq Hst; rfl
    imodintro; iexact Hread
  imodintro; iexact Hg

end Perennial.EtcdGrove.etcd_dist.Skel
