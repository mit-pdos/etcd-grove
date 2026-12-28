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

end
end Perennial.EtcdGrove.etcd_dist.Skel
