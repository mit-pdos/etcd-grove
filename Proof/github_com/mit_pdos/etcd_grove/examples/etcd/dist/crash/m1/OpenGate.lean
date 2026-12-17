/- I-B, I-F, I-L. Preserve the pre-create condition at an early backend commit. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHooks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentICB

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc

@[expose] public section

open Iris Iris.BI Iris.ProofMode
namespace Perennial.EtcdGrove.etcd_dist.Skel
open backend go_etcd_io.etcd.server.v3.etcdserver
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000
noncomputable section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (threshold : Nat)

/-- I-B, I-F, I-L. The writer may switch to the live link only after releasing the opening guard. -/
def gatedLink (γb : GName) (L : TLink GF) : TLink GF :=
  ⟨L.B, fun π s => iprop(L.IL π s ∗ monoNatLbOwn γb threshold),
    by infer_instance, fun _ _ => by infer_instance⟩

theorem gatedLink_release (γ : ApplyNames) (Rw : TRow GF) (L : TLink GF)
    (γr : ReadNames) (k0 : Nat) (γl γb : GName) :
    inv applyN (consInv γ Rw (writerLink (gatedLink threshold γb L) γr k0 γl)) -∗ monoNatLbOwn γb threshold -∗
    inv applyN (consInv γ Rw (writerLink L γr k0 γl)) := by
  iintro #HI #HR
  iapply inv_iff $$ HI
  inext; imodintro
  unfold consInv consLk
  simp only [writerLink, gatedLink]
  isplit
  · iintro ⟨%π, %l, %s, %mi, %w, Ho, Hs, Hrest, #Hrow, HL⟩
    iexists π, l, s, mi, w; iframe Ho Hs Hrest Hrow
    icases HL with (Hb | ⟨#He, ⟨HL, -⟩, Hi⟩)
    · ileft; iexact Hb
    · iright; iframe He HL Hi
  · iintro ⟨%π, %l, %s, %mi, %w, Ho, Hs, Hrest, #Hrow, HL⟩
    iexists π, l, s, mi, w; iframe Ho Hs Hrest Hrow
    icases HL with (Hb | ⟨#He, HL, Hi⟩)
    · ileft; iexact Hb
    · iright; iframe He HL HR Hi

theorem lkCertW_writer_phase (γ : ApplyNames) (L : TLink GF)
    (γr : ReadNames) (k0 : Nat) (γl γb : GName) :
    srvRaftLogInv (GF := GF) γr.raft ∗ (⌜γ.ph.m0.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ⊢
      lkCertW γ (writerLink (gatedLink threshold γb L) γr k0 γl) (srvPr γr k0 γ.ph.ls)
        (fun v m => iprop(ilCert γr k0 (uint.nat γ.ph.m0.1) v m ∗ (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold))) := by
  iintro ⟨#Hlog, #Hseed⟩
  ihave #HC := lkCertW_writer γ (gatedLink threshold γb L) γr k0 γl $$ Hlog
  iunfold lkCertW at HC
  iunfold lkCertW
  iintro !> %v Hp
  ihave Hw := HC $$ %v Hp
  iunfold commitLkW at Hw
  iunfold commitLkW
  iintro %s %m %hpd %hok %hge HL
  imod Hw $$ %s %m %hpd %hok %hge HL with ⟨HL, Hp, #Hc⟩
  imodintro; dsimp only; iframe Hp
  unfold consLk
  simp only [writerLink, gatedLink]
  icases HL with (⟨Hb, Hl, %he⟩ | ⟨#He, ⟨HL, #HR⟩, Hi⟩)
  · have hm : m = γ.ph.m0.1 := by
      unfold commitOk at hok; rw [he] at hok; exact uint_Z_inj.mp (by omega)
    isplitl
    · ileft; iframe Hb Hl; ipureintro; exact he
    · imodintro; iframe Hc; rw [hm]; iexact Hseed
  · isplitl
    · iright; iframe He HL HR Hi
    · imodintro; iframe Hc; iright; iexact HR

/-- I-B, I-F, I-L. Before release the whole database must remain a pre-create image. -/
def beforeRelease (γb : GName) (S : Data) : IProp GF :=
  iprop(⌜preCreateB S⌝ ∨ monoNatLbOwn γb threshold)

instance beforeRelease_persistent (γb : GName) (S : Data) :
    Persistent (beforeRelease (GF := GF) threshold γb S) := by
  unfold beforeRelease; infer_instance

theorem beforeRelease_idx (γb : GName) (S : Data) (m : MetaCI) (hm : metaIs S m) :
    beforeRelease (GF := GF) threshold γb S ⊢ (⌜m.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) := by
  iunfold beforeRelease
  iintro (%hp | #HR)
  · ileft; ipureintro; rw [← metaIdx_of_metaIs hm]; exact preCreateB_metaIdx hp
  · iright; iexact HR

/-- I-B, I-F, I-L. An old timer may still run after its apply generation retired. -/
def openingGate (γb : GName) (γ : ApplyNames) (S : Data) : IProp GF :=
  iprop(beforeRelease threshold γb S ∨ applyRetired γ)

instance openingGate_persistent (γb : GName) (γ : ApplyNames) (S : Data) :
    Persistent (openingGate (GF := GF) threshold γb γ S) := by
  unfold openingGate; infer_instance

theorem openingGate_release (γb : GName) (γ : ApplyNames) :
    monoNatLbOwn (GF := GF) γb threshold ⊢ □ ∀ S, openingGate threshold γb γ S := by
  iintro #HR !> %S
  iunfold openingGate; ileft; iunfold beforeRelease; iright; iexact HR

/-- I-B, I-F. The durable opening row seeds both the lock and the boot link.
The receipt bound below is the one used by `writeGate`. -/
theorem openingGate_seed (c : DataNU) (γc γb : GName) (r : Option Nat)
    (γ : ApplyNames) (Dl Dn : Data) (m : MetaCI) (hm : metaIs Dn m) :
    kbStageB (GF := GF) c γc γb r Dl Dn ⊢ kbStageB c γc γb r Dl Dn ∗
      openingGate 1 γb γ Dn ∗ (⌜m.1 = W64 0⌝ ∨ monoNatLbOwn γb 1) := by
  iintro HK
  icases writeGate_open c γc γb r Dl Dn $$ HK with ⟨HK, #HG⟩
  iframe HK
  ihave #Hbefore : beforeRelease 1 γb Dn $$ []
  · rw [show beforeRelease (GF := GF) 1 γb Dn = writeGate γb Dn from rfl]; iexact HG
  isplitr
  · iunfold openingGate; ileft; iexact Hbefore
  · iapply beforeRelease_idx 1 γb Dn m hm $$ Hbefore

/-- I-F. At first start, the actual open preimage supplies the condition on the
boot link and the lock guard for every choice of future backend names. -/
theorem openingGate_preCreate (γb : GName) (γA : ApplyNames) (π0 : ApplyPhys) (D : Data)
    (hm : metaIs D π0.m0) (hD : bkImage.bkPreImage D) :
    ⊢ (⌜π0.m0.1 = W64 0⌝ ∨ monoNatLbOwn (GF := GF) γb threshold) ∗
      □ (∀ γ : BNames, openingGate threshold γb (γA.withPh (futPhys π0 γ)) D) := by
  ihave #HD : beforeRelease threshold γb D $$ []
  · iunfold beforeRelease; ileft; ipureintro
    exact ⟨bkImage.bkPreImage_metaIdxOf hD, hD⟩
  isplitr
  · iapply beforeRelease_idx threshold γb D π0.m0 hm $$ HD
  · iintro !> %γ; iunfold openingGate; ileft; iexact HD

theorem openingGate_createMeta (γb : GName) (γ : ApplyNames) (st : BSess) :
    openingGate (GF := GF) threshold γb γ st.S ⊢ openingGate threshold γb γ (st.create mvcc.metaBI).S := by
  unfold openingGate
  iintro (Hw | Hr)
  · ileft; iunfold beforeRelease at Hw; iunfold beforeRelease
    icases Hw with (%h | #HR)
    · ileft; ipureintro
      have hp : bkPreImageU (st.create mvcc.metaBI).S := by
        unfold BSess.create; simp only [mvcc.metaBI]
        rcases h.2 with he | he
        · rw [he]; exact Or.inr (by simp)
        · rw [he]; exact Or.inr (by simp)
      exact ⟨bkImage.bkPreImage_metaIdxOf hp, hp⟩
    · iright; iexact HR
  · iright; iexact Hr

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
theorem openingGate_advance (γb : GName) (γ : ApplyNames) (st st1 st' : BSess)
    (hs : dget st1.S schema.metaName schema.ciKeyBytes = none →
      dget st.S schema.metaName schema.termKeyBytes = none →
      dget st.S schema.metaName schema.raftTermKeyBytes = none → st1.S = st.S) :
    openingGate (GF := GF) threshold γb γ st.S -∗
      (⌜dget st1.S schema.metaName schema.ciKeyBytes = none⌝ ∨ monoNatLbOwn γb threshold ∨ applyRetired γ) -∗
      (⌜st' = st1⌝ ∨ □ monoNatLbOwn γb threshold) -∗ openingGate threshold γb γ st'.S := by
  unfold openingGate beforeRelease
  iintro Hg Hidx Hdirty
  icases Hdirty with (%he | #HR)
  · subst st'
    icases Hidx with (%hi | #HR | #Hr)
    · icases Hg with ((%hp | #HR) | #Hr)
      · have hz : st1.S = st.S := by
          apply hs hi
          · rcases hp.2 with h|h <;> simp [h, dget]
          · rcases hp.2 with h|h <;> simp [h, dget]
        ileft; ileft; ipureintro; rw [hz]; exact hp
      · ileft; iright; iexact HR
      · iright; iexact Hr
    · ileft; iright; iexact HR
    · iright; iexact Hr
  · ileft; iright; iexact HR

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
/-- I-B, I-F, I-L. The save step records whether the consistent index is still absent. -/
def openedHs (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (γB : BNames) (S : Data) : IProp GF :=
  iprop(openSeedHk γr k0 γA π0 P γB S ∗
    (⌜dget S schema.metaName schema.ciKeyBytes = none⌝ ∨ monoNatLbOwn γb threshold ∨
      applyRetired (γA.withPh (futPhys π0 γB))))

theorem opened_hHs (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (γB : BNames) (S : Data) (m : MetaCI) (hm : metaIs S m) :
    (iprop(□ (ilCert γr k0 (uint.nat π0.m0.1) (rbData P S) m.1 ∗
       (⌜m.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ∨ applyRetired (γA.withPh (futPhys π0 γB)))) : IProp GF)
    ⊢ □ openedHs threshold γb γr k0 γA π0 P γB S := by
  iintro #H !>
  iunfold openedHs
  isplitr
  · ihave #Hok := openSeed_hHs γr k0 γA π0 P γB S m hm $$ []
    · iintro !>
      icases H with (⟨#Hc, -⟩ | #Hr)
      · ileft; iexact Hc
      · iright; iexact Hr
    iexact Hok
  · icases H with (⟨-, (%hz | #HR)⟩ | #Hr)
    · ileft; ipureintro; rw [hm.1, hz]; rfl
    · iright; ileft; iexact HR
    · iright; iright; iexact Hr

open _root_.Perennial.go_etcd_io.etcd.server.v3.storage in
theorem opened_hHk (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (hH : storage.hooksParams P) (γB : BNames) (st st1 st' : BSess)
    (hs : dget st1.S schema.metaName schema.ciKeyBytes = none →
      dget st.S schema.metaName schema.termKeyBytes = none →
      dget st.S schema.metaName schema.raftTermKeyBytes = none → st1.S = st.S)
    (hp : hookLastStep st1 st') :
    openingGate (GF := GF) threshold γb (γA.withPh (futPhys π0 γB)) st.S -∗
    □ openedHs threshold γb γr k0 γA π0 P γB st1.S -∗ (⌜st' = st1⌝ ∨ □ monoNatLbOwn γb threshold) -∗
    openingGate threshold γb (γA.withPh (futPhys π0 γB)) st'.S ∗
      □ (srvHk γr k0 (uint.nat π0.m0.1) P st'.S ∗ beforeRelease threshold γb st'.S ∨
        applyRetired (γA.withPh (futPhys π0 γB))) := by
  unfold openedHs
  iintro #HG ⟨#HS, #Hi⟩ Hr
  ihave #HG' := openingGate_advance threshold γb (γA.withPh (futPhys π0 γB)) st st1 st' hs $$ HG Hi Hr
  iframe HG'
  imodintro
  ihave #HK := openSeed_hHk γr k0 γA π0 P hH γB st1 st' hp $$ HS
  iunfold openSeedHk at HK
  iunfold openingGate at HG'
  icases HG' with (#HG | #HR)
  · icases HK with (#HK | #HR)
    · ileft; iframe HK HG
    · iright; iexact HR
  · iright; iexact HR


/-- I-B, I-F, I-L. A selected commit keeps the full opening image until release. -/
def openedHk (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (γB : BNames) (S : Data) : IProp GF :=
  iprop(srvHk γr k0 (uint.nat π0.m0.1) P S ∗ beforeRelease threshold γb S ∨
    applyRetired (γA.withPh (futPhys π0 γB)))

instance openedHk_persistent (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (γB : BNames) (S : Data) :
    Persistent (openedHk (GF := GF) threshold γb γr k0 γA π0 P γB S) := by
  unfold openedHk; infer_instance

/-- I-B, I-L. After release, the extra opening condition follows from the stage
receipt. Snapshot freeze can use the original save and last-step rules unchanged. -/
theorem openedHk_release (γb : GName) (γr : ReadNames) (k0 : Nat) (γA : ApplyNames)
    (π0 : ApplyPhys) (P : BParams) (hH : storage.hooksParams P) (γB : BNames) :
    monoNatLbOwn (GF := GF) γb threshold ⊢
      □ (∀ (S : Data) (m : MetaCI), ⌜metaIs S m⌝ -∗
        □ ilCert γr k0 (uint.nat π0.m0.1) (rbData P S) m.1 -∗ □ openedHk threshold γb γr k0 γA π0 P γB S) ∗
      □ (∀ (st1 st' : BSess), ⌜hookLastStep st1 st'⌝ -∗
        □ openedHk threshold γb γr k0 γA π0 P γB st1.S -∗ □ openedHk threshold γb γr k0 γA π0 P γB st'.S) := by
  iintro #HR
  ihave #Hrel : □ (∀ S, □ openSeedHk γr k0 γA π0 P γB S -∗ □ openedHk threshold γb γr k0 γA π0 P γB S) $$ []
  · iintro !> %S #H !>
    iunfold openSeedHk at H; iunfold openedHk
    icases H with (#H | #Hr)
    · ileft; iframe H; iunfold beforeRelease; iright; iexact HR
    · iright; iexact Hr
  isplitr
  · iintro !> %S %m %hm #Hc
    iapply Hrel $$ %S
    iapply openSeed_hHs γr k0 γA π0 P γB S m hm
    imodintro; ileft; iexact Hc
  · iintro !> %st1 %st' %hs #Hk
    iapply Hrel $$ %st'.S
    iapply openSeed_hHk γr k0 γA π0 P hH γB st1 st' hs
    imodintro
    iunfold openSeedHk; iunfold openedHk at Hk
    icases Hk with (⟨#H, -⟩ | #Hr)
    · ileft; iexact H
    · iright; iexact Hr

variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- I-L, I-B. Derive both hook obligations at the actual future backend names.
The ordinary backend is demanded only for a nonzero index or a dirty configuration. -/
theorem openSeed_hooksGuarded (γb : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specG (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (cl : Cluster) (γA : ApplyNames) (π0 : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lgh : Loc)
    (hP : ciKeys P) (hH : storage.hooksParams P) (γr : ReadNames) (k0 : Nat) (lw γl : GName)
    (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG (monoNatLbOwn γb threshold) bh
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩ lgh ∗
      isCI ci γA.ci (srvCIP cl γA.reg γA.dn) ∗ srvTermPos cl ∗
      inv applyN (consInv γA TRow.triv (writerLink (gatedLink threshold γb (srvLink γr.raft.raft lw)) γr k0 γl)) ∗ srvRaftLogInv γr.raft ∗
      (⌜π0.m0.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ⊢
      hooksOkG (fun γ => openingGate threshold γb (γA.withPh (futPhys π0 γ)))
        P (fun _ => W) (openSeedPk cl γA π0 P Ir Q) (storage.hooksIface bh)
        (openSeedPr γr k0 π0) (openedHk threshold γb γr k0 γA π0 P) := by
  iintro ⟨#Hspkg, #Hbpkg, #Hsch, #Hcpkg, #Hh, #Hci, #Htp, #Hinv, #Hlog, #Hseed⟩
  iunfold hooksOkG
  iintro !> %γ %b %t #Hb #Ht
  let α := γA.withPh (futPhys π0 γ)
  let G := openingGate (GF := GF) threshold γb α
  let Pk := openSeedPk cl γA π0 P Ir Q γ
  let Pr := openSeedPr (GF := GF) γr k0 π0 γ
  let Hk := openedHk (GF := GF) threshold γb γr k0 γA π0 P γ
  let Hs := openedHs (GF := GF) threshold γb γr k0 γA π0 P γ
  let Hc := fun v m => iprop(ilCert (GF := GF) γr k0 (uint.nat π0.m0.1) v m ∗
    (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold))
  let L := srvLink (GF := GF) γr.raft.raft lw
  let Lk := writerLink (gatedLink threshold γb L) γr k0 γl
  let ix : GoInterfaceOk := ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.cindex.consistentIndex.ty, #ci⟩
  ihave #Hprom : ▷ □ (□ (∀ S, G S) -∗ isBackend γ P W Pk b Pr) $$ []
  · inext; iintro !> #HG
    iapply isBackendS_isBackend γ P W Pk Pk iprop(True) b Pr (Hk := Hk)
    iapply isBackendSG_release G γ P W Pk Pk iprop(True) b Pr Hk $$ Hb HG
  ihave #Hdirty : ▷ □ (□ monoNatLbOwn γb threshold -∗ isBackend γ P W Pk b Pr) $$ []
  · inext; iintro !> #HR
    iapply Hprom
    iapply openingGate_release threshold γb α $$ HR
  ihave #Hs1 : ▷ storage.saveSpec γ P Pk b t ix Pr Hs $$ []
  · inext
    ihave #Hrl : regdOrLink α γ $$ []
    · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
    ihave #Hinv' : inv applyN (consInv α TRow.triv Lk) $$ []
    · rw [show consInv (GF := GF) α TRow.triv Lk = consInv γA TRow.triv Lk from rfl]; iexact Hinv
    ihave #Hlc : lkCertW α Lk Pr Hc $$ []
    · rw [show lkCertW (GF := GF) α Lk Pr Hc = lkCertW α Lk (srvPr γr k0 α.ph.ls)
        (fun v m => iprop(ilCert γr k0 (uint.nat α.ph.m0.1) v m ∗
          (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold))) from rfl]
      iapply lkCertW_writer_phase threshold α L γr k0 γl γb $$ [$Hlog $Hseed]
    iapply ci_saveSpecCG (Rw := TRow.triv) cl hSave hPut hUR hID hName hSafe α ci γ P W Pk b
      t hP hH Lk (Ir γ) (Q γ) (hQ γ) Pr Hc Hs (opened_hHs threshold γb γr k0 γA π0 P γ) Pr
    iframe Hbpkg Hsch Hcpkg Ht Hci Htp Hinv' Hrl Hlc
    iintro !> %v %m %hne #Hc
    iapply Hprom
    icases Hc with (⟨-, (%he | #HR)⟩ | #Hr)
    · exact (hne he).elim
    · iapply openingGate_release threshold γb α $$ HR
    · iintro !> %S; unfold G openingGate; iright; iexact Hr
  unfold hooksSpecHG
  iright
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty, #bh⟩
  isplitr; · ipureintro; exact ⟨rfl, Or.inl (by unfold go_etcd_io.etcd.server.v3.storage.BackendHooks.ty; rfl)⟩
  iintro !> %st %stop %m %u %Φ !> ⟨#HG, Hl, HPk, HPr, %Hpre, Hpay⟩ HΦ
  ihave Hs2 : ▷ storage.saveReq γ P Pk b t ix iprop(True) iprop(True) Pr Hs $$ []
  · inext
    iapply storage.saveReq_of_saveSpec γ P Pk b t ix Pr Hs
    iexact Hs1
  iapply (hOn (monoNatLbOwn γb threshold) γ P W Pk Pr Pr Hs b t bh ix lgh st
      iprop(True) iprop(True) stop m u hH) $$ [Hl HPk HPr Hs2 Hpay]
  · iframe Hspkg Hbpkg Hsch Hh Hs2 Hdirty Ht Hl HPk HPr Hpay
    ipureintro; exact Hpre
  iintro !> ⟨%st', Hl, HPk, -, HPr, ⟨%st1, #HHs, %hz, Hd, %Hst1⟩, Hpay, %Hst⟩
  icases opened_hHk threshold γb γr k0 γA π0 P hH γ st st1 st' hz Hst1 $$ HG HHs Hd with ⟨HG', #HHk⟩
  iapply HΦ
  iexists st'
  iunfold openedHk
  iframe HG' Hl HPk HPr HHk Hpay
  ipureintro; exact Hst

end
end Perennial.EtcdGrove.etcd_dist.Skel
