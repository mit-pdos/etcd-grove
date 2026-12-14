/- I-L, I-B. Selection and retirement at a delayed backend commit. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentRegistry
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentInstall

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-L. A share of the selected names and a batch mirror exclude a
retired hook. Even in the frozen state the invariant retains a quarter
of the current mirror, in addition to the two halves a retired lock
would account for. No assumption about uniqueness of registry entries. -/
theorem writer_mirror_hook (γ : ApplyNames) (πs : ApplyPhys) (hmt : πs.mt = γ.ph.mt)
    (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (H : IProp GF) (F : CoPset) (hF : ↑applyN ⊆ F) (q : Qp) :
    ⊢ inv applyN (consInv γ Rw Lk) -∗ ghostVar γ.cur q πs -∗ batchLockInv γ TM -∗
      (H ∨ applyRetired γ) ={F}=∗ ghostVar γ.cur q πs ∗ batchLockInv γ TM ∗ H := by
  iintro #Hinv Hcu Hb (H | #Hr)
  · imodintro; iframe Hcu Hb H
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm, Hml, -⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, Hcur, Hi, Hrest, -⟩
  icombine Hcu Hcur gives %Heq
  obtain ⟨-, hs⟩ := Heq
  subst π
  iunfold consRest at Hrest
  icases Hrest with ⟨Ha, Hret, -, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨-, %nd, -, -, Hdead, -⟩
  icases writer_retired_suffix γ πs l nd (ciEff (γ.withPh πs) s.k) mm.1
    $$ [$Hr $Hml $Ha $Hret $Hdead] with ⟨%hmem, Hml, -, Hret, -⟩
  have hm : γ.ph ∈ l := List.mem_of_mem_drop hmem
  iunfold retiredInv at Hret
  icases (BigSepL.bigSepL_mem_acc hm) $$ Hret with ⟨⟨%mr, Hmr, -⟩, -⟩
  icombine Hml Hmr gives %he
  obtain ⟨-, rfl⟩ := he
  ihave Hfull := (ghostVar_split_half γ.ph.mt 1 _).2 $$ [Hml Hmr]
  · iframe
  ihave Hsame : ghostVar πs.mt 1 mm.1 $$ [Hfull]
  · rw [hmt]; iexact Hfull
  icases Hi with (Ha | Hf)
  · iunfold consInvAt at Ha
    icases Ha with ⟨-, -, Hm, -⟩
    icombine Hsame Hm gives %hv
    exfalso; exact Qp_one_add_not_le _ hv.1
  iunfold consFrozen at Hf
  icases Hf with ⟨-, -, -, Hm, -⟩
  icombine Hsame Hm gives %hv
  exfalso; exact Qp_one_add_not_le _ hv.1

/-- I-L. Specialize the mirror argument at the exact selected names. -/
theorem writer_selected_hook (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (H : IProp GF) (F : CoPset) (hF : ↑applyN ⊆ F) (q : Qp) :
    ⊢ inv applyN (consInv γ Rw Lk) -∗ ghostVar γ.cur q γ.ph -∗ batchLockInv γ TM -∗
      (H ∨ applyRetired γ) ={F}=∗ ghostVar γ.cur q γ.ph ∗ batchLockInv γ TM ∗ H := by
  exact writer_mirror_hook γ γ.ph rfl Rw Lk TM H F hF q

/-- I-L. Lift a live law through a hook resolver. The guard belongs to
the commit payload. The observation, private Last, and rest view stay
at the same names for the entire lifetime. -/
theorem writer_guard_commit (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) [∀ S, Persistent (Hk S)] (Lk : TLink GF) (G : IProp GF)
    (resolve : ∀ (TM : MetaCI → IProp GF) (H : IProp GF) (F : CoPset), ↑applyN ⊆ F →
      ⊢ inv applyN (consInv (γ.withPh π) TRow.triv Lk) -∗ G -∗ batchLockInv (γ.withPh π) TM -∗
        (H ∨ applyRetired (γ.withPh π)) ={F}=∗ G ∗ batchLockInv (γ.withPh π) TM ∗ H)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (kbStageB c γc γb r) Hk (srvFloorLast π.q) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ G ∗ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))) (srvFloorLast π.q) := by
  intro Pk
  have hd : (↑applyN : CoPset) ## ↑(dbNs path) := by
    unfold applyN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hc : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have hF : (↑applyN : CoPset) ⊆ (⊤ ∖ ↑bk.γB.db.ns) ∖ ↑cmtN := by
    rw [hns]
    intro p h
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full,
      fun e => hd p ⟨h, e⟩⟩, fun e => hc p ⟨h, e⟩⟩
  unfold cmtLastLawR
  iintro ⟨#Hi, #HL⟩ !> %Dl %Dn %S %X (#Hr | ⟨Hcu, HK⟩) Hlast Ho HPr #Hhook
  · icases obsInX_floorLast c.γ.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q Dn S X $$ [Ho Hlast] with
        ⟨⟨-, #Hnew⟩, Ho, -⟩
    · iframe Ho Hlast
    imodintro
    iframe Hnew Ho HPr
    ileft; iexact Hr
  iunfold obsInX at Ho
  icases Ho with ⟨Hw, Hb, Hrest⟩
  imod resolve (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    (Hk S) _ hF $$ Hi Hcu Hb Hhook with ⟨Hcu, Hb, #HH⟩
  imod HL $$ %Dl %Dn %S %X HK Hlast [Hw Hb Hrest] HPr [] with ⟨HK, Hnew, Ho, HPr⟩
  · iunfold obsInX; iframe Hw Hb Hrest
  · iintro !>; iexact HH
  imodintro
  iframe Hnew Ho HPr
  iright; iframe Hcu HK

/-- I-L, I-B. A delayed commit at the opener's hook. The live payload
keeps a share of the selected names until directory sync. The detached
payload already contains the matching durable receipt. Both paths
preserve the private Last and the actual observation and rest view. -/
theorem writer_selected_commit (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) [∀ S, Persistent (Hk S)] (Lk : TLink GF) (q : Qp)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (kbStageB c γc γb r) Hk (srvFloorLast π.q) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ ghostVar γ.cur q π ∗ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))) (srvFloorLast π.q) := by
  exact writer_guard_commit c γc γb ρ r γ π bk hP Ir Q Pr Hk Lk
    (ghostVar γ.cur q π) (fun TM H F hF => writer_selected_hook (γ.withPh π) TRow.triv Lk TM H F hF q)
    path hns

/-- I-B, I-L. Recover the selection share before changing the physical
names at the apply swap. The directory's live right forces the current
payload. Leave the receipt in the old commit invariant for timers. -/
theorem writer_selected_sync (c : DataNU) (γf γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (q : Qp) (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) (Hk : Data → IProp GF)
    (D : Data) (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ ghostVar γ.cur q γ.ph ∗ kbStageB c γc γb r Dl Dn)
    cmtInvKcH γB P W Pk Pkh Pr i0 K IC Out gic gout γt Hk ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ ghostVar γ.cur q γ.ph ∗ srvRetired ρ ∗
        ∃ ρ' γc' : GName, ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  intro K
  let R : IProp GF := iprop(srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗ □ (⌜0 < j⌝ → floorNz γf))
  let Q : IProp GF := iprop(ghostVar γ.cur q γ.ph ∗ srvRetired ρ ∗ ∃ ρ' γc' : GName, ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗
    kbStageB c γc' γb (some j) D D ∗ floorCeilB γf γc' j ∗ monoNatLbOwn γf j)
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  have hu' : ∀ Dl Dn, K Dl Dn ∗ R ⊢ |==> (K Dl Dn ∗ Q) := by
    intro Dl Dn
    unfold K R Q
    iintro ⟨HK, Hl, Hfloor, #Hcl, #Hd, #Hnz⟩
    icases writer_current ρ (iprop(ghostVar γ.cur q γ.ph ∗ kbStageB c γc γb r Dl Dn))
      $$ [$Hl $HK] with ⟨Hl, Hcu, HK⟩
    imod writer_install c γf γc γb ρ r Dl Dn D u j hu hj $$ [Hl HK Hfloor Hcl Hd Hnz]
      with ⟨#Hret, Hnew⟩
    · iframe Hl Hfloor Hcl Hd Hnz
      iright; iexact HK
    imodintro
    isplitr
    · ileft; iexact Hret
    · iframe Hcu Hret Hnew
  iintro ⟨#Hi, Ht, Hnc, HR⟩
  iunfold cmtInvKcH at Hi
  icases Hi with ⟨-, -, -, -, -, -, #Hi⟩
  iapply writer_payload_update γB P W Pk Pkh Pr i0 K γt Hk _ writer_install_mask R Q hu'
  iframe Hi Ht Hnc HR

/-- I-B, I-S. The commit invariant's step and sync laws at the same
payload as the delayed hook. The guard stays in the payload.
Only the cap lower bound or the receipt escapes to a sync caller. -/
theorem writer_guard_laws (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (G : IProp GF) :
    let K := fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨ G ∗ kbStageB c γc γb r Dl Dn);
    ⊢ kbStepI K (kbStageIC c γb) ∗
      kbSyncI K (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) := by
  intro K
  isplitr
  · ihave #Hstep := kbStageB_stepI (GF := GF) c γc γb r
    iunfold kbStepI at Hstep
    iunfold kbStepI
    iintro !> %Dl %Dn %S HK #Hic
    unfold K
    icases HK with (#Hr | ⟨Hcu, HK⟩)
    · imodintro; ileft; iexact Hr
    imod Hstep $$ %Dl %Dn %S HK [] with HK
    · iintro !>; iexact Hic
    imodintro; iright; iframe Hcu HK
  · iapply writer_sync_lift ρ (fun Dl Dn => iprop(G ∗ kbStageB c γc γb r Dl Dn))
      (fun D => monoNatLbOwn γc (uint.nat (metaIdx D)))
    ihave #Hsync := kbStageB_sync (GF := GF) c γc γb r
    iunfold kbSyncI at Hsync
    iunfold kbSyncI
    iintro !> %Dl %Dn ⟨Hcu, HK⟩
    imod Hsync $$ %Dl %Dn HK with ⟨HK, -⟩
    iunfold kbStageB at HK
    icases HK with ⟨%n, Ha, Hd, %hp, Hc⟩
    ihave #Hlb := monoNatLbOwn_get γc 1 (uint.nat (metaIdx Dn)) $$ Hc
    imodintro
    isplitl
    · isplitl [Hcu]
      · iexact Hcu
      iunfold kbStageB; iexists n; iframe Ha Hd Hc; ipureintro; exact hp
    · iintro !>; iexact Hlb

/-- I-L. The selected payload keeps its share across every step and sync. -/
theorem writer_selected_laws (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (q : Qp) :
    let K := fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨ ghostVar γ.cur q γ.ph ∗ kbStageB c γc γb r Dl Dn);
    ⊢ kbStepI K (kbStageIC c γb) ∗
      kbSyncI K (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) := by
  exact writer_guard_laws c γc γb ρ r (ghostVar γ.cur q γ.ph)

/-- I-L. The selection share comes from the existing curOwn half.
The residual quarter and the state half stay with the apply thread.
After sync, recombining restores exactly the input to ci_swap_auG. -/
theorem writer_selected_split (γ : ApplyNames) (s : ApplyState) :
    applyThread (GF := GF) γ s ⊣⊢
      (ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.cur (1 : Qp).half.half γ.ph) ∗
        ghostVar γ.cur (1 : Qp).half.half γ.ph := by
  unfold applyThread curOwn
  constructor
  · iintro ⟨Hs, Hcu⟩
    icases (ghostVar_split_half γ.cur (1 : Qp).half γ.ph).1 $$ Hcu with ⟨Ha, Hb⟩
    iframe Hs Ha Hb
  · iintro ⟨⟨Hs, Ha⟩, Hb⟩
    iframe Hs
    iapply (ghostVar_split_half γ.cur (1 : Qp).half γ.ph).2 $$ [$Ha $Hb]

end Perennial.EtcdGrove.etcd_dist.Skel
