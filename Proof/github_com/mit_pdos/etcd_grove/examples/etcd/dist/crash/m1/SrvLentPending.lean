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
The commit invariant stays open at the smaller mask. Return notCrashed
immediately so the filesystem and member updates can use it. -/
theorem writer_payload_access (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [∀ Dl Dn, Timeless (KB Dl Dn)]
    (γt : GName) (Hk : Data → IProp GF) (E : CoPset) (he : (↑cmtN : CoPset) ⊆ E) :
    cmtInvLastR γB P W Pk Pkh Pr KB γt Hk ∗ token γt ∗ notCrashed ⊢
      |={E, E ∖ ↑cmtN}=> notCrashed ∗ ∃ Dl Dn : Data, KB Dl Dn ∗
        (KB Dl Dn ={E ∖ ↑cmtN, E}=∗ token γt) := by
  iintro ⟨#Hi, Ht, Hnc⟩
  iunfold cmtInvLastR at Hi
  icases Hi with ⟨%Last, -, -, #Hinv⟩
  imod inv_acc he $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dn, %Dl, %io, Hq, Hdb, >HK, Hlast, Hfk, Hregs, Hct⟩ | Hsw | ⟨Hst, Hds, Hb⟩)
  · imodintro; iframe Hnc; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hq Hdb HK Hlast Hfk Hregs Hct] with -
    · inext; ileft; iunfold cmtBodyLast; ileft
      iexists Dn, Dl, io
      iframe Hq Hdb HK Hlast Hfk Hregs Hct
    imodintro; iexact Ht
  · -- (#92 landing 2b-3 stage 2) the swapping case
    ihave Hsw := later_mono (cmtSwapL_kb γB P W Pk KB Last) $$ Hsw
    icases Hsw with ⟨%Dl, %Dn, >HK, Hback⟩
    imodintro; iframe Hnc; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hback HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; ileft
      iapply Hback $$ %KB HK
    imodintro; iexact Ht
  icases Hb with (⟨%Dl, %Dn, %io, Hq, Hdb, >HK, Hct⟩ | ⟨%Dn, Hra, Hb⟩)
  · imodintro; iframe Hnc; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hds Hq Hdb HK Hct] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      ileft; iexists Dl, Dn, io; iframe Hq Hdb HK Hct
    imodintro; iexact Ht
  icases Hb with (⟨%Dl, %io, Hq, Hfd, >HK⟩ | >Htaken)
  · imodintro; iframe Hnc; iexists Dl, Dn; iframe HK; iintro HK
    imod Hclose $$ [Hst Hds Hra Hq Hfd HK] with -
    · inext; ileft; iunfold cmtBodyLast; iright; iright; iframe Hst Hds
      iright; iexists Dn; iframe Hra
      ileft; iexists Dl, io; iframe Hq Hfd HK
    imodintro; iexact Ht
  · iexfalso; iapply token_exclusive γt $$ Ht Htaken

/-- I-B, I-L. Supply the new payload to the file open at the reserved
names. Keep the old commit invariant open while the member and the
filesystem decide. Retry restores the exact old pair. Success returns
the outgoing guard and leaves its timer a permanent retirement receipt. -/
theorem writer_install_open (c : DataNU) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat)
    (γB : BNames) (P : BParams) (W Pk Pkh : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (i0 : Fs.Ino)
    (γt : GName) (Hk : Data → IProp GF)
    (G G' : IProp GF) [Timeless G] (D : Data) (u j : Nat) (hu : u ≤ j)
    (E : CoPset) (he : (↑cmtN : CoPset) ⊆ E) :
    let K := fun Dl Dn => iprop(srvRetired ρ ∨ G ∗ kbStageB c γc γb r Dl Dn)
    let K' := iprop(srvRetired ρ' ∨ G' ∗ kbStageB c γc' γb (some j) D D)
    let R := iprop(srvLive ρ ∗ floorCeilB γf γc u ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ G')
    cmtInvLastR γB P W Pk Pkh Pr K γt Hk ∗ token γt ∗ notCrashed ∗
      bootClosed γb ∗ □ (⌜0 < j⌝ → floorNz γf) ∗ R ⊢ |={E, E ∖ ↑cmtN}=> notCrashed ∗
        (⌜uint.nat (metaIdx D) = j⌝ -∗ dbCertS c.γ (some j) D -∗ K' ∗
          ((K' ={E ∖ ↑cmtN, E}=∗ token γt ∗ R) ∧
           (|={E ∖ ↑cmtN, E}=> token γt ∗ srvRetired ρ ∗ G ∗ srvLive ρ' ∗
             floorCeilB γf γc' j ∗ monoNatLbOwn γf j))) := by
  intro K K' R
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  unfold R K'
  iintro ⟨#Hi, Ht, Hnc, #Hcl, #Hnz, Hl, Hf, Hl', Hcap', HG'⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0 K γt Hk E he $$ [$Hi $Ht $Hnc]
    with ⟨Hnc, %Dl, %Dn, HK, Hclose⟩
  unfold K
  icases writer_current ρ (iprop(G ∗ kbStageB c γc γb r Dl Dn)) $$ [$Hl $HK] with ⟨Hl, HG, HK⟩
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, Hpair, -, Hcap⟩
  iunfold bootClosed at Hcl
  ihave %hn := monoNatLbOwn_valid γb (1 : Qp).half n 3 $$ Ha Hcl
  ihave #Hlb := monoNatLbOwn_get γc' 1 (uint.nat (metaIdx D)) $$ Hcap'
  imodintro; iframe Hnc
  iintro %hj #Hd
  isplitl [Ha Hcap' HG']
  · iright; iframe HG'
    iunfold kbStageB
    iexists n
    ihave Hnew := writer_snapshot_pair c.γ (n < 3) j D $$ Hd
    iframe Ha Hnew Hcap'
    ipureintro; omega
  isplit
  · iintro HK
    icases writer_current ρ' (iprop(G' ∗ kbStageB c γc' γb (some j) D D)) $$ [$Hl' $HK]
      with ⟨Hl', HG', HK⟩
    iunfold kbStageB at HK
    icases HK with ⟨%m, Ha, -, -, Hcap'⟩
    ihave %hm := monoNatLbOwn_valid γb (1 : Qp).half m 3 $$ Ha Hcl
    imod Hclose $$ [HG Ha Hpair Hcap] with Ht
    · iright; iframe HG
      iunfold kbStageB
      iexists m
      ihave Hpair := dsKBP_mono c.γ (o := n < 3) (o' := m < 3) (by omega) r Dl Dn $$ Hpair
      iframe Ha Hpair Hcap
      ipureintro; omega
    imodintro; iframe Ht Hl Hf Hl' Hcap' HG'
  imod srvLive_retire ρ $$ Hl with #Hret
  ihave #Hj : monoNatLbOwn γc' j $$ []
  · rw [← hj]; iexact Hlb
  imod floorCeilB_install γf γc γc' u j hu $$ Hf Hj Hnz with ⟨Hf, #Hj'⟩
  imod Hclose $$ [] with Ht
  · ileft; iexact Hret
  imodintro; iframe Ht Hret HG Hl' Hf Hj'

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
      cmtInvLastR γB P W Pk Pkh Pr K γt Hk ∗ token γt ∗ notCrashed ⊢
      |={E, E ∖ ↑cmtN}=> applyThread γ s ∗ dghostVar π.wr (DFrac.own 1) false ∗
        (ghostVar γ.cur q π ={E ∖ ↑cmtN, E}=∗ srvLive ρ ∗ token γt ∗ notCrashed) := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, Hst, Hl, #Hc, Ht, Hnc⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0 K γt Hk E he $$ [$Hc $Ht $Hnc]
    with ⟨Hnc, %Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  icases HG with (Hw | Hsel)
  · imodintro; iframe Hst Hw
    iintro Hsel
    imod Hback $$ [Hsel HK] with Ht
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

/-- I-L. After the old timer hands back its guard, the current apply
worker rules out an unselected generation and recovers its full half. -/
theorem writer_pending_rejoin (γ : ApplyNames) (s : ApplyState) (Rw : TRow GF)
    (Lk : TLink GF) (E : CoPset) (he : ↑applyN ⊆ E) :
    inv applyN (consInv γ Rw Lk) ∗
      (ghostVar γ.st (1 : Qp).half s ∗ ghostVar γ.cur (1 : Qp).half.half γ.ph) ∗
      (dghostVar γ.ph.wr (DFrac.own 1) false ∨
        ∃ πs : ApplyPhys, ⌜πs.mt = γ.ph.mt⌝ ∗ ghostVar γ.cur (1 : Qp).half.half πs) ⊢
      |={E}=> applyThread γ s := by
  iintro ⟨#Hi, ⟨Hst, Hcu⟩, HG⟩
  icases HG with (Hw | Hsel)
  · imod writer_pending_current_false γ Rw Lk _ E he $$ [$Hi $Hcu $Hw] with Hfalse
    iexfalso; iexact Hfalse
  icases Hsel with ⟨%πs, -, Hsel⟩
  icombine Hcu Hsel gives %heq
  obtain ⟨-, he⟩ := heq
  subst πs
  ihave Hthread := (writer_selected_split γ s).2 $$ [$Hst $Hcu $Hsel]
  imodintro; iexact Hthread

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
      cmtInvKcH γB P W Pk Pkh Pr K IC Out gic gout γt Hk ∗ token γt ∗ notCrashed ∗
      srvLive ρ ∗ floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ⊢
      |={Fs.osAuMask ∖ ↑dataBN}=> token γt ∗ notCrashed ∗ applyThread γ s ∗ srvRetired ρ ∗
        ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗ kbStageB c γc' γb (some j) D D ∗
          floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  intro K
  haveI : ∀ Dl Dn, Timeless (K Dl Dn) := fun _ _ => by unfold K; infer_instance
  iintro ⟨#Hi, Hst, #Hc, Ht, Hnc, Hl, Hfloor, #Hcl, #Hd, Hl', Hc', #Hnz⟩
  iunfold cmtInvKcH at Hc
  icases Hc with ⟨-, -, -, -, -, -, #Hc⟩
  imod writer_payload_access γB P W Pk Pkh Pr i0 K γt Hk _ writer_install_mask $$ [$Hc $Ht $Hnc]
    with ⟨Hnc, %Dl, %Dn, HK, Hback⟩
  unfold K
  icases HK with (#Hr | ⟨HG, HK⟩)
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  imod writer_pending_rejoin γ s Rw Lk _ writer_pending_mask $$ [$Hi $Hst $HG] with Hthread
  imod writer_install_reserved c γf γc γb ρ ρ' γc' r Dl Dn D u j hu hj
    $$ [Hl HK Hfloor Hcl Hd Hl' Hc'] with ⟨#Hret, Hnew⟩
  · iframe Hl Hfloor Hcl Hd Hl' Hc' Hnz; iright; iexact HK
  imod Hback $$ [] with Ht
  · ileft; iexact Hret
  imodintro; iframe Ht Hnc Hthread Hret Hnew

end Perennial.EtcdGrove.etcd_dist.Skel
