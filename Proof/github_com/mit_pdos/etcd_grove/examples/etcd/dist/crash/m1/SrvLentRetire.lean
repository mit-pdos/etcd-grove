/- I-F, I-L, I-B. Separate durable replacement from the apply switch. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentGeneration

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

/-- I-B. A replacement file starts with its actual snapshot provenance.
The stored configuration supplies the committed log at this index. -/
theorem writer_snapshot_pair (γ : SrvRaft) (o : Prop) (j : Nat) (D : Data) :
    dbCertS (GF := GF) γ (some j) D ⊢ dsKBP γ o (some j) D D := by
  iintro #Hd
  ihave #Hcopy := Hd
  iunfold dbCertS at Hcopy
  icases Hcopy with ⟨-, ⟨%m, #Hconf, -⟩, -⟩
  icases confAt_committed γ.cl _ m $$ Hconf with ⟨%C, #Hlb, %hb⟩
  ihave #Hp : dbCertP γ o (some j) D $$ []
  · iunfold dbCertS at Hd
    icases Hd with ⟨#Hi, Hm, #Hr⟩
    iunfold dbCertP
    iframe Hm Hr; ileft; iexact Hi
  iunfold dsKBP
  iexists C
  iunfold skelClb
  iframe Hlb Hp
  isplitr
  · ipureintro
    have hi := (Img_dataOf_iff C D).2 hb
    exact ⟨hi, hi, Nat.le_refl _⟩
  iintro %hne
  exact False.elim (hne rfl)

/-- I-B. The directory owner can always extract the real pair for the
currently named file. The retirement receipt is specific to this open. -/
theorem writer_current (ρ : GName) (K : IProp GF) :
    srvLive ρ ∗ (srvRetired ρ ∨ K) ⊢ srvLive ρ ∗ K := by
  iintro ⟨Hl, (#Hr | HK)⟩
  · iexfalso; iapply srvLive_retired ρ $$ [$Hl $Hr]
  · iframe Hl HK

/-- I-B. Choose the incoming receipt and cap before fixing the mode.
The caller keeps both resources private until the durable rename. This
step does not consume the outgoing stage or move the floor. -/
theorem writer_install_reserve (D : Data) :
    ⊢ |==> ∃ ρ' γc' : GName, srvLive (GF := GF) ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) := by
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ', Hl'⟩
  imod (mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D))) with ⟨%γc', Hc', -⟩
  imodintro; iexists ρ', γc'
  iunfold srvLive; iframe Hl' Hc'

/-- I-B, I-F. Install at the names fixed by the opener's mode.
Only this durable step retires the outgoing name and moves the floor. -/
theorem writer_install_reserved (c : DataNU) (γf γc γb ρ ρ' γc' : GName) (r : Option Nat) (Dl Dn D : Data)
    (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    srvLive (GF := GF) ρ ∗ (srvRetired ρ ∨ kbStageB c γc γb r Dl Dn) ∗
      floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗
      srvLive ρ' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx D)) ∗ □ (⌜0 < j⌝ → floorNz γf) ==∗
      srvRetired ρ ∗ ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗
        kbStageB c γc' γb (some j) D D ∗ floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  iintro ⟨Hl, HK, Hf, #Hcl, #Hd, Hl', Hc', #Hnz⟩
  icases writer_current ρ (kbStageB c γc γb r Dl Dn) $$ [$Hl $HK] with ⟨Hl, HK⟩
  iunfold kbStageB at HK
  icases HK with ⟨%n, Ha, -, -, -⟩
  iunfold bootClosed at Hcl
  ihave %hn := monoNatLbOwn_valid γb (1 : Qp).half n 3 $$ Ha Hcl
  ihave Hpair := writer_snapshot_pair c.γ (n < 3) j D $$ Hd
  imod srvLive_retire ρ $$ Hl with #Hret
  ihave #Hlb := monoNatLbOwn_get γc' 1 (uint.nat (metaIdx D)) $$ Hc'
  ihave #Hj : monoNatLbOwn γc' j $$ []
  · rw [hj]; iexact Hlb
  imod floorCeilB_install γf γc γc' u j hu $$ Hf Hj Hnz with ⟨Hf, #Hj'⟩
  imodintro
  iframe Hret
  by_cases he : ρ = ρ'
  · subst ρ'
    iexfalso
    iapply srvLive_retired ρ $$ [Hl']
    iframe Hl' Hret
  isplitr; · ipureintro; exact he
  iframe Hl' Hf Hj'
  iunfold kbStageB
  iexists n
  iframe Ha Hpair Hc'
  ipureintro; omega

/-- I-B, I-F. Resource update for the directory owner at durable
replacement. Reuse the old payload's stage half exactly once, allocate
the new cap at the installed index, and raise the existing floor.
The caller must keep srvLive until the old file is no longer reachable
by crash recovery. The apply protocol's history does not supply it. -/
theorem writer_install (c : DataNU) (γf γc γb ρ : GName) (r : Option Nat) (Dl Dn D : Data)
    (u j : Nat) (hu : u ≤ j) (hj : uint.nat (metaIdx D) = j) :
    srvLive (GF := GF) ρ ∗ (srvRetired ρ ∨ kbStageB c γc γb r Dl Dn) ∗
      floorCeilB γf γc u ∗ bootClosed γb ∗ dbCertS c.γ (some j) D ∗ □ (⌜0 < j⌝ → floorNz γf) ==∗
      srvRetired ρ ∗ ∃ ρ' γc' : GName, ⌜ρ ≠ ρ'⌝ ∗ srvLive ρ' ∗
        kbStageB c γc' γb (some j) D D ∗ floorCeilB γf γc' j ∗ monoNatLbOwn γf j := by
  iintro ⟨Hl, HK, Hf, #Hcl, #Hd, #Hnz⟩
  imod writer_install_reserve (GF := GF) D with ⟨%ρ', %γc', Hl', Hc'⟩
  imod writer_install_reserved c γf γc γb ρ ρ' γc' r Dl Dn D u j hu hj
    $$ [$Hl $HK $Hf $Hcl $Hd $Hl' $Hc' $Hnz] with ⟨#Hret, Hnew⟩
  imodintro; iframe Hret; iexists ρ', γc'; iexact Hnew

/-- I-L. Detached commits can change the old file's data. They retain
the old lock's private lower bound. They need neither writer shares
nor any right to advance the installed file's floor. -/
theorem writer_detached (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    srvRetired (GF := GF) ρ ⊢ cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr
      (fun Dl Dn => iprop(srvRetired ρ ∨ kbStageB c γc γb r Dl Dn))
      (fun _ => iprop(True)) (srvFloorLast π.q) := by
  intro Pk
  unfold cmtLastLawR
  iintro #Hr !> %Dl %Dn %S %X - Hlast Ho HPr -
  icases obsInX_floorLast c.γ.cl γ π bk.γB bk.P hP (mvccW bk.gx) Ir Q Dn S X $$ [Ho Hlast] with
      ⟨⟨-, #Hnew⟩, Ho, -⟩
  · iframe Ho Hlast
  imodintro
  iframe Hnew Ho HPr
  ileft; iexact Hr

/-- I-B, I-L. Register one commit law at open. It retains exactly the
same lock and view predicate through replacement. A delayed hook or
commit may discover retirement first. Both receipts name this open. -/
theorem writer_commit_lift (c : DataNU) (γc γb ρ : GName) (r : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (bk : mvcc.KBReal) (hP : ciKeys bk.P)
    (Ir : IProp GF) (Q : w64 → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) :
    let Pk := batchLockInv (γ.withPh π) (metaTMR c.γ.cl π bk.γB bk.P Ir Q)
    cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr (kbStageB c γc γb r) Hk (srvFloorLast π.q) ⊢
      cmtLastLawR bk.γB bk.P (mvccW bk.gx) Pk Pr
        (fun Dl Dn => iprop(srvRetired ρ ∨ kbStageB c γc γb r Dl Dn))
        (fun S => iprop(srvRetired ρ ∨ Hk S)) (srvFloorLast π.q) := by
  intro Pk
  unfold cmtLastLawR
  iintro #HL !> %Dl %Dn %S %X HK Hlast Ho HPr #Hhook
  icases HK with (#Hr | HK)
  · ihave #Hret := writer_detached c γc γb ρ r γ π bk hP Ir Q Pr $$ Hr
    iunfold cmtLastLawR at Hret
    iapply Hret $$ %Dl %Dn %S %X [] Hlast Ho HPr []
    · ileft; iexact Hr
    · iintro !>; itrivial
  icases Hhook with (#Hr | #Hk)
  · ihave #Hret := writer_detached c γc γb ρ r γ π bk hP Ir Q Pr $$ Hr
    iunfold cmtLastLawR at Hret
    iapply Hret $$ %Dl %Dn %S %X [] Hlast Ho HPr []
    · ileft; iexact Hr
    · iintro !>; itrivial
  imod HL $$ %Dl %Dn %S %X HK Hlast Ho HPr [] with ⟨HK, Hnew, Ho, HPr⟩
  · iintro !>; iexact Hk
  imodintro
  iframe Hnew Ho HPr
  iright; iexact HK

/-- I-S. A sync on a detached file yields only its receipt. It gives no
lower bound on the new cap. -/
theorem writer_sync_lift (ρ : GName) (KB : Data → Data → IProp GF) (Out : Data → IProp GF) :
    kbSyncI KB Out ⊢ kbSyncI (fun Dl Dn => iprop(srvRetired ρ ∨ KB Dl Dn))
      (fun D => iprop(srvRetired ρ ∨ Out D)) := by
  unfold kbSyncI
  iintro #H !> %Dl %Dn (#Hr | HK)
  · imodintro
    isplitr
    · ileft; iexact Hr
    · iintro !>; ileft; iexact Hr
  imod H $$ %Dl %Dn HK with ⟨HK, #Ho⟩
  imodintro
  isplitl
  · iright; iexact HK
  · iintro !>; iright; iexact Ho

end Perennial.EtcdGrove.etcd_dist.Skel
