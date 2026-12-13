/- I-W, I-CU. Join the open WAL's pending owner to the recovered contents. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartReopenLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-W. Reading the first encoded varint fixes the member ID independently of the cluster ID. -/
private theorem metaMember {id cid id' cid' : w64} (he : walMetaEnc id cid = walMetaEnc id' cid') : id = id' := by
  simp only [walMetaEnc_bytes, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at he
  have h := congrArg Wire.readVarint he
  rw [walMeta_readVal, walMeta_readVal] at h
  have hnat := (Prod.mk.inj (Option.some.inj h)).1
  word

/-- I-W, I-S. The read at the old cut is still present in the extended WAL.
Its snapshot certificate is at the store's pinned generation. -/
theorem pendingRead (cl : Cluster) (sd : w64 → IProp etcdDistGF) (md : Robust.WalMeta)
    (Hs H : WalHist) (m : Nat) (σ : StorContents) (hpre : Hs <+: H)
    (hnz : Robust.walNz Hs ≠ []) (hr : walRead Hs = some σ) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    storeCertR cl sd (walAbsOfHist md H m) ⊢ walReadOk cl (fun j => Robust.SDK sd (uint.nat j)) σ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hmem : rsOf σ ∈ Skel.Model.hist (walOf (walAbsOfHist md H m)) := by
    have hσ : σ ∈ Robust.walReadsOf Hs := List.mem_of_getLast? (Robust.walReadsOf_getLast? hnz hr)
    rw [List.prefix_iff_eq_take.1 hpre, Robust.walReadsOf_take] at hσ
    simp only [walAbsOfHist, walOf_made, Skel.Model.hist]
    exact List.mem_map_of_mem (List.mem_of_mem_take hσ)
  iunfold storeCertR
  iintro ⟨%C, %A, #HC, %hW, #HA⟩
  obtain ⟨hok, hrecs⟩ := hW.2 _ hmem
  iunfold walReadOk
  isplitl
  · iexists C
    iunfold skelClb at HC
    iframe HC
    ipureintro; exact Robust.readCmt_of_walOk hok
  iunfold walSnapDur
  rcases walRead_snapBase hr with ⟨hn, -⟩ | ⟨sm, hm, hb⟩
  · ileft; ipureintro; exact hn
  iright; iexists sm
  isplitr; · ipureintro; exact hm
  imodintro
  iapply HA $$ %(uint.nat sm.Index')
  ipureintro
  have he : σ.b = uint.nat sm.Index' := by simp [StorContents.b, hb]
  rw [← he]
  exact hrecs σ.b (by simp [rsOf])

/-- I-W. Consume a single credit at the pending store. The pin fixes the metadata
and the pending authority bounds both the boot length and the backend provenance. -/
theorem pendingBoot (γw γb γf : GName) (xc : CrashNames) (a : WalA etcdDistGF)
    (sd : w64 → IProp etcdDistGF) (Hs : WalHist) (S : RaftState)
    (h : WalH etcdDistGF) (σ : StorContents) (r : Option Nat)
    (hnz : Robust.walNz Hs ≠ []) (hr : walRead Hs = some σ)
    (E : CoPset) (hW : ↑walStoreRN ⊆ E) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    storeInvR a γw c.γ.cl (memberIdD d i) sd (c.γ.snapLoc (memberIdD d i)) ∗ histSR γw Hs S ∗ allocPendR γw (1 : Qp).half ∗
      storeBindR γw γb xc ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗
      (□ ∀ j, ⌜r = some j⌝ → seamLb c d bl L γf j) ∗
      ghostVar (GF := etcdDistGF) (WalU.auxOf γw).2.1 (1 : Qp).half
        ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
      notCrashed (hC := L.goose_crashGS) ∗ £ 1 ⊢ |={E}=>
      notCrashed (hC := L.goose_crashGS) ∗ allocPendR γw (1 : Qp).half ∗
      ghostVar (GF := etcdDistGF) (WalU.auxOf γw).2.1 (1 : Qp).half
        ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
      ⌜(∃ cid, h.md = walMetaEnc (memberIdD d i) cid) ∧ c.γ.cl.bootLen ≤ σ.commit ∧
        ∀ j, r = some j → j ≤ σ.commit⌝ ∗
      walReadOk c.γ.cl (fun j => Robust.SDK sd (uint.nat j)) σ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hinv, #Hhist, Hp, #Hb, #Hcv, #Hlb, Hhalf, Hnc, Hlc⟩
  iunfold storeInvR at Hinv
  imod inv_acc hW $$ Hinv with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with (Hcore | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso
    iapply notCrashed_crashed $$ Hnc Hcr
  iunfold storeCoreR at Hcore
  icases Hcore with ⟨%p, %Hs', %S', %γsh, %mid, %mcid, %Hcur, %m, Hbody, #Hown, Hraft⟩
  iunfold storeCoreTR at Hbody
  icases Hbody with ⟨Hrep, #Hsr, #Hgs, Hct, Hpin⟩
  icases histSR_agree γw _ _ _ _ $$ Hhist Hsr with %he
  obtain ⟨rfl, rfl⟩ := he
  iunfold storeRaftR at Hraft
  icases Hraft with (⟨Hrs, Hpend⟩ | ⟨-, Ha, -⟩)
  rotate_left
  ·
    iexfalso
    iapply allocPendR_allocatedR γw _ $$ Hp Ha
  icases ghostVar_agree (WalU.auxOf γw).2.1 _ _ _ _ $$ Hhalf Hpin with %he
  subst p
  iunfold walRepRS at Hrep
  icases Hrep with (⟨%τ, %dr, %hbad, -⟩ | ⟨%hpin, #Hcert⟩)
  · exact absurd hbad.1 (by simp)
  have hmd := hpin.2 h.γ.inc h.γh h.md rfl
  iunfold storePreR at Hpend
  icases Hpend with ⟨Hpend, Hsh, #Htie, #Hcs, %hok⟩
  iunfold bootPendingR at Hpend
  icases Hpend with ⟨Hpend, %hsaved⟩
  ihave #Hread := pendingRead L _ _ _ _ _ _ σ hok.2.2.2.2.1 hnz hr $$ Hcert
  icases seamProvenance c d bl L γw γb γf xc Hs r $$ [$Hpend $Hb $Hcv $Hlb] with ⟨Hpend, %hp⟩
  imod Hclose $$ [Hct Hpin Hrs Hpend Hsh] with -
  · inext
    ileft
    iunfold storeCoreR
    iexists ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR), Hs, S, γsh, mid, mcid, Hcur, m
    iframe Hown
    isplitr [Hrs Hpend Hsh]
    · iunfold storeCoreTR
      iframe Hsr Hgs Hct Hpin
      iunfold walRepRS
      iright
      iframe Hcert
      ipureintro; exact hpin
    · iunfold storeRaftR
      ileft; iframe Hrs
      iunfold storePreR
      iframe Hsh Htie Hcs
      isplitl
      · iunfold bootPendingR; iframe Hpend; ipureintro; exact hsaved
      ipureintro; exact hok
  imodintro
  iframe Hnc Hp Hhalf Hread
  ipureintro
  obtain ⟨⟨cid, he⟩, hboot⟩ := hsaved
  simp only [hr, Option.getD_some] at hboot hp
  exact ⟨⟨cid, hmd.trans he⟩, hboot, hp⟩

/-- I-CU, I-W, I-R. Join the actual Open result and the read-back at the original
history. The pending owner supplies the boot bound and read certificate before
the C12 handle advances to the post-drop history. -/
theorem restart_toC (a : Inputs) (ha : a.lb = seamLb c d bl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    walR.toC.law (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg)
      (catchUpRecord (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)))
      c.γ.cl cfg (memberIdD d i) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro E γw γd γf wl hp esl sp mp so r md hW _ hE hso
  simp only [seamWI, member, ImgR.ofParts, parts, memberParts, extra, realExtra, ha]
  iintro ⟨⟨%g0, #Hsd0⟩, ⟨%γf', %g, %γb, %xc, %Hs, %S, #Hsd, #Hb, #Hcv, #Hr, %hnz, #Hi, Hp, Ho⟩,
    Hrd, Hsnap, Hnc, Hlc, -, #Hlb⟩
  ihave %he := sdAtR_agree γw g0 γf g γf' $$ Hsd0 Hsd
  obtain ⟨_, rfl⟩ := he
  iunfold readRR at Hrd
  icases Hrd with ⟨%Hs', %p, %id, %cid, %σr, %esL, #Hat, %hrd, Hmp, Hhs, #Hsl, Hents⟩
  ihave #Hhist := histSR_histAtR γw Hs S $$ Hr
  icases histAtR_agree γw _ _ $$ Hhist Hat with %heq
  subst Hs'
  obtain ⟨_, hmd, disk, ⟨σ, id0, cid0, _, hf, _, _⟩, hAll⟩ := hrd
  simp only [Bool.false_eq_true, ↓reduceIte] at hf
  have hr := hf.2.1
  iunfold walWOR at Ho
  icases Ho with ⟨%area, %h, %τ, %mid, %mcid, %Hs0, %qp, %ho, #Hinv, #Hkeep, #HareaHist,
    Hpin, Hw, Hok, Harea, Htail⟩
  -- (I-S; ledger "T3 restart consumer", "The walk") the provenance's non-return arm `NRB` is refuted here, at the
  -- returning `Open`: m1's `NR` is `False` until its realization (lead 51's torn flag), so the arm is eliminated
  ihave #Hlb' : iprop(□ ∀ j, ⌜r = some j⌝ → seamLb c d bl L γf j) $$ []
  · iintro !> %j %hj
    icases Hlb $$ %j %hj with (Hj | Hn)
    · iExactEq Hj; rfl
    · iunfold ImgR.NRB at Hn
      icases Hn with ⟨%w0, -, HF⟩
      iexfalso; iExactEq HF; rfl
  imod pendingBoot c d bl i L γw γb γf xc area _ Hs S h σ r hnz hr E hW $$
      [Hpin Hp Hnc Hlc] with ⟨Hnc, Hp, Hpin, %hboot, #Hread⟩
  · iframe Hinv Hr Hp Hb Hcv Hpin Hnc Hlc
    imodintro; iexact Hlb'
  obtain ⟨⟨cid', hid⟩, hcomm, hprov⟩ := hboot
  have hid' := metaMember (hmd.symm.trans (ho.2.1.symm.trans hid))
  subst id
  imod seam_open_owner c d bl i L cfg E hW hE γw γf g γb xc S Hs wl (snapPairOf (so.map SnapC.model)) md hnz $$
      [Hp Hpin Hw Hok Harea Htail Hnc] with ⟨Hnc, %B, %σ', Hopen, %ho'⟩
  · iframe Hsd Hb Hr Hp Hi Hnc
    iunfold walWOR
    iexists area, h, τ, mid, mcid, Hs0, qp
    iframe Hinv Hkeep HareaHist Hpin Hw Hok Harea Htail
    ipureintro; exact ho
  obtain ⟨hr', hlast, hbase⟩ := ho'
  obtain rfl : σ = σ' := Option.some.inj (hr.symm.trans hr')
  have hrr := walReopenRead_eq hf hAll
  ihave Hst : hsOpt hp σ.hs $$ [Hhs]
  · rw [← hrr.1]; iapply walHsIn_hsOptC; iExactEq Hhs; rfl
  ihave Hez := entsPtsZ_of_walEntsIn esl esL disk.H disk.cut p σr σ hf.2.2.2.2.2.2.2.1 hAll hrr.2 $$ [$Hsl $Hents]
  imod (typedPointsto_dfractional (GF := etcdDistGF) _ _).dfractional_persist _ $$ Hmp with #Hmp
  imodintro
  iframe Hnc
  iexists (.made md B B.length), S, cid
  iframe Hmp
  isplitl [Hopen Hsnap Hst Hez]
  · iunfold catchUpRecord
    rw [← hlast]
    isplitl [Hopen]
    · iexact Hopen
    iunfold walRecRowsC
    dsimp only
    iframe Hst Hez
    obtain ⟨co, hso⟩ := hso
    iexists co
    rw [hbase]
    iExactEq Hsnap
    exact congrArg (snapOptCC (GF := etcdDistGF) sp (DFrac.own 1)) hso
  isplitr
  · ipureintro; exact ⟨B, by rw [hmd]⟩
  rw [← hlast]
  isplitr; · ipureintro; exact hcomm
  isplitr; · ipureintro; exact hprov
  isplitr
  · imodintro
    isimp only [hr, Option.getD_some] at Hi
    iexact Hi
  isplitr
  · imodintro; iExactEq Hread; rfl
  ipureintro; simp [StorContents.b, hbase]

#print axioms restart_toC

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
