/- I-L, I-B. The incoming backend before the apply swap. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentSelected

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

/-- I-L. The unopened write flag belongs to the incoming generation.
Every retired record has already discarded that flag at true, including
the boot prefix. In the selected case only the mirror name has to
be fixed before open. The actual selected names are existential
because futPhys fills in the backend names later. -/
theorem writer_pending_hook (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (TM : MetaCI → IProp GF) (H : IProp GF) (F : CoPset) (hF : ↑applyN ⊆ F) (q : Qp) :
    let G : IProp GF := iprop(dghostVar γ.ph.wr (DFrac.own 1) false ∨
      ∃ πs : ApplyPhys, ⌜πs.mt = γ.ph.mt⌝ ∗ ghostVar γ.cur q πs);
    ⊢ inv applyN (consInv γ Rw Lk) -∗ G -∗ batchLockInv γ TM -∗
      (H ∨ applyRetired γ) ={F}=∗ G ∗ batchLockInv γ TM ∗ H := by
  intro G
  unfold G
  iintro #Hinv (Hw | Hcu) Hb Hh
  rotate_left
  · icases Hcu with ⟨%πs, %hmt, Hcu⟩
    imod writer_mirror_hook γ πs hmt Rw Lk TM H F hF q $$ Hinv Hcu Hb Hh with ⟨Hcu, Hb, HH⟩
    imodintro; iframe Hb HH; iright; iexists πs; iframe Hcu; ipureintro; exact hmt
  icases Hh with (HH | #Hr)
  · imodintro; iframe Hb HH; ileft; iexact Hw
  iunfold batchLockInv at Hb
  icases Hb with ⟨%mm, Hml, -⟩
  iinv Hinv with Hi Hclose
  imod Hi with Hi
  iunfold consInv at Hi
  icases Hi with ⟨%π, %l, %s, %mi, %w, -, -, Hrest, -⟩
  iunfold consRest at Hrest
  icases Hrest with ⟨Ha, Hret, -, Hbr⟩
  iunfold bootRest at Hbr
  icases Hbr with ⟨-, %nd, -, -, Hdead, -⟩
  icases writer_retired_suffix γ π l nd (ciEff (γ.withPh π) s.k) mm.1
    $$ [$Hr $Hml $Ha $Hret $Hdead] with ⟨%hmem, -, -, Hret, -⟩
  have hm : γ.ph ∈ l := List.mem_of_mem_drop hmem
  iunfold retiredInv at Hret
  icases (BigSepL.bigSepL_mem_acc hm) $$ Hret with ⟨⟨%mr, -, -, #Hdone, -⟩, -⟩
  icases dghostVar_agree γ.ph.wr false _ true _ $$ Hw Hdone with %he
  exact absurd he (by decide)

/-- I-L, I-B. One commit law throughout announcement, selection and
retirement, using the actual opening hook disjunction. -/
theorem writer_pending_commit (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) [∀ S, Persistent (Hk S)] (Lk : TLink GF) (q : Qp)
    (path : GoString) (hns : bk.γB.db.ns = dbNs path) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    inv applyN (consInv (γ.withPh π) TRow.triv Lk) ∗
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (kbStageB c γc γb r) Hk (srvFloorLast π.q) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨
          (dghostVar π.wr (DFrac.own 1) false ∨
            ∃ πs : ApplyPhys, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs) ∗ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(Hk S ∨ applyRetired (γ.withPh π))) (srvFloorLast π.q) := by
  exact writer_guard_commit c γc γb ρ r γ π bk hP Ir Q Pr Hk Lk
    iprop(dghostVar π.wr (DFrac.own 1) false ∨
      ∃ πs : ApplyPhys, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs)
    (fun TM H F hF => writer_pending_hook (γ.withPh π) TRow.triv Lk TM H F hF q)
    path hns

/-- I-B, I-S. Sync exposes the same guarded cap in both live phases. -/
theorem writer_pending_laws (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (q : Qp) :
    let K := fun Dl Dn => iprop(srvRetired (GF := GF) ρ ∨
      (dghostVar γ.ph.wr (DFrac.own 1) false ∨
        ∃ πs : ApplyPhys, ⌜πs.mt = γ.ph.mt⌝ ∗ ghostVar γ.cur q πs) ∗ kbStageB c γc γb r Dl Dn);
    ⊢ kbStepI K (kbStageIC c γb) ∗
      kbSyncI K (fun D => iprop(srvRetired ρ ∨ monoNatLbOwn γc (uint.nat (metaIdx D)))) := by
  exact writer_guard_laws c γc γb ρ r iprop(dghostVar γ.ph.wr (DFrac.own 1) false ∨
    ∃ πs : ApplyPhys, ⌜πs.mt = γ.ph.mt⌝ ∗ ghostVar γ.cur q πs)

/-- I-B. Borrow exactly the current pair's payload for an atomic
operation and return it at the same pair before the operation closes.
The commit invariant stays open at the smaller mask. -/
theorem writer_payload_access (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset) (he : (↑cmtN : CoPset) ⊆ E) :
    cmtInvLastR γB P W Pk Pkh Pr i0 KB γt Hk ∗ token γt ∗ notCrashed ⊢
      |={E, E ∖ ↑cmtN}=> ∃ Dl Dn : Data, KB Dl Dn ∗
        (KB Dl Dn ={E ∖ ↑cmtN, E}=∗ token γt ∗ notCrashed) := by
  iintro ⟨#Hi, Ht, Hnc⟩
  iunfold cmtInvLastR at Hi
  icases Hi with ⟨%Last, -, -, #Hinv⟩
  imod inv_acc he $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dn, %Dl, Hdb, >HK, Hlast, Hfk, Hregs, Hct⟩ | ⟨Hst, Hb⟩)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hdb HK Hlast Hfk Hregs Hct] with -
    · inext; ileft; iunfold cmtBodyLast; ileft
      iexists Dn, Dl
      iframe Hdb HK Hlast Hfk Hregs Hct
    imodintro; iframe Ht Hnc
  icases Hb with (⟨%Dl, %Dn, Hdb, >HK, Hct⟩ | ⟨%Dn, Hra, Hb⟩)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hdb HK Hct] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iframe Hst
      ileft; iexists Dl, Dn; iframe Hdb HK Hct
    imodintro; iframe Ht Hnc
  icases Hb with (⟨%Dl, Hfd, >HK⟩ | >Htaken)
  · imodintro; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hra Hfd HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iframe Hst
      iright; iexists Dn; iframe Hra
      ileft; iexists Dl; iframe Hfd HK
    imodintro; iframe Ht Hnc
  · iexfalso; iapply token_exclusive γt $$ Ht Htaken

/-- I-L, I-B. Before SetBackend, the applier has recovered its whole
half of cur from the outgoing directory sync. Together with consInv
this excludes any selected share in the incoming payload. Take the
unwritten flag for the swap and return the new share at its close. -/
theorem writer_pending_access (γ : ApplyNames) (s : ApplyState) (π : ApplyPhys)
    (Rw : TRow GF) (Lk : TLink GF) (ρ : GName) (q : Qp)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset)
    (he : ↑cmtN ⊆ E) (ha : ↑applyN ⊆ E ∖ ↑cmtN) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨
      (dghostVar π.wr (DFrac.own 1) false ∨
        ∃ πs : ApplyPhys, ⌜πs.mt = π.mt⌝ ∗ ghostVar γ.cur q πs) ∗ KB Dl Dn);
    inv applyN (consInv γ Rw Lk) ∗ applyThread γ s ∗ srvLive ρ ∗
      cmtInvLastR γB P W Pk Pkh Pr i0 K γt Hk ∗ token γt ∗ notCrashed ⊢
      |={E, E ∖ ↑cmtN}=> applyThread γ s ∗ dghostVar π.wr (DFrac.own 1) false ∗
        (ghostVar γ.cur q π ={E ∖ ↑cmtN, E}=∗ srvLive ρ ∗ token γt ∗ notCrashed) := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, Hst, Hl, #Hc, Ht, Hnc⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0 K γt Hk E he $$ [$Hc $Ht $Hnc]
    with ⟨%Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  icases HG with (Hw | Hsel)
  · imodintro; iframe Hst Hw
    iintro Hsel
    imod Hback $$ [Hsel HK] with ⟨Ht, Hnc⟩
    · iright; iframe HK; iright; iexists π; iframe Hsel; ipureintro; rfl
    imodintro; iframe Hl Ht Hnc
  icases Hsel with ⟨%πs, -, Hsel⟩
  imod inv_acc ha $$ Hi with ⟨Hinv, Hclose⟩
  imod Hinv with Hinv
  iunfold applyThread at Hst
  icases Hst with ⟨-, Hcu⟩
  icases consInv_open γ Lk $$ [$Hinv $Hcu] with ⟨Ha, Hb, -⟩
  iunfold curOwn at Ha Hb
  ihave Hfull := (ghostVar_split_half γ.cur 1 γ.ph).2 $$ [$Ha $Hb]
  icombine Hfull Hsel gives %hv
  exfalso; exact Qp_one_add_not_le _ hv.1

/-- I-B, I-L. Directory sync can consult the apply invariant with the
old commit invariant open. -/
theorem writer_pending_mask : (↑applyN : CoPset) ⊆ (Fs.osAuMask ∖ ↑dataBN) ∖ ↑cmtN := by
  have h1 : (↑Fs.osN : CoPset) ## ↑applyN := by
    unfold Fs.osN applyN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑Fs.osShN : CoPset) ## ↑applyN := by
    unfold Fs.osShN applyN; exact ndot_ne_disjoint nroot (by decide)
  have h3 : (↑dataBN : CoPset) ## ↑applyN := by
    unfold dataBN applyN; exact ndot_ne_disjoint nroot (by decide)
  have h4 : (↑applyN : CoPset) ## ↑cmtN := by
    unfold applyN cmtN bN; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h1 q ⟨hn, hq⟩⟩,
      fun hn => h2 q ⟨hn, hq⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩, fun hn => h4 q ⟨hq, hn⟩⟩

/-- I-L. The current generation cannot still own the incoming flag.
Both the ordinary and the frozen apply protocol own wrOwn. -/
theorem writer_pending_current_false (γ : ApplyNames) (Rw : TRow GF) (Lk : TLink GF)
    (q : Qp) (E : CoPset) (he : ↑applyN ⊆ E) :
    inv applyN (consInv γ Rw Lk) ∗ ghostVar γ.cur q γ.ph ∗
      dghostVar γ.ph.wr (DFrac.own 1) false ⊢ |={E}=> False := by
  iintro ⟨#Hi, Hcu, Hnew⟩
  imod inv_acc he $$ Hi with ⟨Hinv, Hclose⟩
  imod Hinv with Hinv
  iunfold consInv at Hinv
  icases Hinv with ⟨%π, %l, %s, %mi, %w, Hcur, Ha, Hr, -⟩
  icombine Hcu Hcur gives %heq
  obtain ⟨-, rfl⟩ := heq
  icases consParts_ph γ l s mi w $$ [$Ha $Hr] with ⟨Ha, -⟩
  ihave Hw : wrOwn γ w $$ [Ha]
  · icases Ha with (Ha | Hf)
    · iunfold consInvAt at Ha
      icases Ha with ⟨-, -, -, Hw, -⟩
      iexact Hw
    iunfold consFrozen at Hf
    icases Hf with ⟨-, -, -, -, Hw, -⟩
    iexact Hw
  imod wrOwn_done γ w $$ Hw with #Hdone
  iunfold wrDone at Hdone
  icases dghostVar_agree γ.ph.wr false _ true _ $$ Hnew Hdone with %h
  exact absurd h (by decide)

/-- I-B, I-L. At the next durable replacement, the applying thread's
quarter identifies the outgoing record. Recover the other quarter from
the selected payload and return the complete applyThread for the swap.
The new receipt and cap are the ones reserved before fixing the mode. -/
theorem writer_pending_sync (c : DataNU) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat)
    (γ : ApplyNames) (s : ApplyState) (Rw : TRow GF) (Lk : TLink GF)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) (Hk : Data → IProp GF)
    (D : Data) (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨
      (dghostVar γ.ph.wr (DFrac.own 1) false ∨
        ∃ πs : ApplyPhys, ⌜πs.mt = γ.ph.mt⌝ ∗ ghostVar γ.cur (1 : Qp).half.half πs) ∗ kbStageB c γc γb r Dl Dn);
    inv applyN (consInv γ Rw Lk) ∗
      (ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.cur (1 : Qp).half.half γ.ph) ∗
      cmtInvKcH γB P W Pk Pkh Pr i0 K IC Out gic gout γt Hk ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ applyThread γ s ∗ srvRetired ρ ∗
        ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, ⟨Hst, Hcu⟩, #Hc, Ht, Hnc, Hl, Hfloor, #Hcl, #Hd, Hl', Hc', #Hnz⟩
  iunfold cmtInvKcH at Hc
  icases Hc with ⟨-, -, -, -, -, -, #Hc⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0 K γt Hk _ writer_install_mask $$ [$Hc $Ht $Hnc]
    with ⟨%Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  icases HG with (Hw | Hsel)
  · imod writer_pending_current_false γ Rw Lk _ _ writer_pending_mask $$ [$Hi $Hcu $Hw] with Hfalse
    iexfalso; iexact Hfalse
  icases Hsel with ⟨%πs, -, Hsel⟩
  icombine Hcu Hsel gives %heq
  obtain ⟨-, he⟩ := heq
  subst πs
  ihave Hthread := (writer_selected_split γ s).2 $$ [$Hst $Hcu $Hsel]
  imod writer_install_reserved c γf γc γb ρ ρ' γc' r Dl Dn D u j hu hj
    $$ [Hl HK Hfloor Hcl Hd Hl' Hc'] with ⟨#Hret, Hnew⟩
  · iframe Hl Hfloor Hcl Hd Hl' Hc' Hnz; iright; iexact HK
  imod Hback $$ [] with ⟨Ht, Hnc⟩
  · ileft; iexact Hret
  imodintro; iframe Ht Hnc Hthread Hret Hnew

end Perennial.EtcdGrove.etcd_dist.Skel
