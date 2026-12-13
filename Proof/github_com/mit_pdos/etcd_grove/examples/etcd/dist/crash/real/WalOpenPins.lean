/- I-W, I-R. The recovery observations needed before opening the migrated store. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (WOk recover walDurCommitGe)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

/-- I-W. The final read is among the cuts covered by the durable bound. -/
theorem walBoot_le {C : List LogEntry} {A : List Nat} {w : WalAbs} {σ : StorContents}
    (hok : WOk (P := skelP) C (walOf w) A) (hr : w.contents? = some σ)
    {j : Nat} (hb : walDurCommitGe (P := skelP) (walOf w) j) : j ≤ σ.commit := by
  cases w with
  | none => cases hr
  | made md H m =>
    change H.getLast? = some σ at hr
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hr
    have hm := hok.1 md _ m rfl
    simp only [List.length_map, List.length_append, List.length_singleton] at hm
    have h := hb md _ m rfl ys.length (by simp) hm
    simpa [List.getElem_append_right, rsOf] using h

/-- I-W. Both sources of the data store's bound have the same meaning after the pin is set. (WAL lead 73, ledger "The
slot pins the keep's list name") A restart's open shoots the slot at tag `0`: no live list name, so `walPinNz γf` is
refuted; a restart generation's floor reads the boot pin's at-rest WAL instead (lead 70's plan). -/
theorem walLbF_set [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] {C : List LogEntry} {A : List Nat} {w : WalAbs} {σ : StorContents}
    (hok : WOk (P := skelP) C (walOf w) A) (hr : w.contents? = some σ)
    (γf γw γb : GName) :
    ⊢ walBootPin (GF := GF) γf w -∗ rnCommitLb γb σ.commit -∗ walPinPend γf ==∗
      walPinF γf (γw, γb) ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗ □ (walPinNz γf -∗ False) := by
  iintro #Hboot #Hlb Hpend
  imod walPinPend_set0 γf γw γb $$ Hpend with ⟨#Hpin, #HpinK⟩
  imodintro
  isplitr
  · iexact Hpin
  isplitr
  rotate_left
  · iexact HpinK
  imodintro
  iintro %j H
  iunfold walLbF at H
  icases H with (⟨%κ, Hk, Hb⟩ | ⟨%w0, H0, %hb⟩)
  · ihave %he := walPinF_agree γf κ (γw, γb) $$ Hk Hpin
    subst κ
    iexact Hb
  · ihave %he := walBootPin_agree γf w0 w $$ H0 Hboot
    subst w0
    iapply rnCommitLb_le γb (walBoot_le hok hr hb.1) $$ Hlb

/-- I-W (WAL lead 19; ledger "W02's `hWh` realized at the member"). **`walLbF_set` at a first start**: the boot pin is
at an unsynced WAL (`PreDB`'s), so `walLbF`'s boot arm gives only `j = 0`, which the keep's commit bound has from the
start (`monoNatLbOwn_0`). -/
theorem walLbF_setFresh {w : WalAbs} (hns : ¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (P := skelP) (walOf w))
    (γf γw cm γb : GName) :
    ⊢ walBootPin (GF := GF) γf w -∗ rnCommitLb γb 0 -∗ walPinPend γf ==∗
      walPinF γf (γw, γb) ∗ (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗ walPinK γf γw cm γb := by
  iintro #Hboot #Hlb Hpend
  imod walPinPend_setK γf γw cm γb $$ Hpend with ⟨#HpinK, #Hpin⟩
  imodintro
  isplitr
  · iexact Hpin
  isplitr
  rotate_left
  · iexact HpinK
  imodintro
  iintro %j H
  iunfold walLbF at H
  icases H with (⟨%κ, Hk, Hb⟩ | ⟨%w0, H0, %hb⟩)
  · ihave %he := walPinF_agree γf κ (γw, γb) $$ Hk Hpin
    subst κ
    iexact Hb
  · ihave %he := walBootPin_agree γf w0 w $$ H0 Hboot
    subst w0
    have hj : j = 0 := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact h
      · exact absurd (hb.2 h) hns
    subst hj
    iexact Hlb

/-- I-W. Read back the closed files without consuming their representation. -/
theorem walRestRepAt_facts (a : WalA GF) (i : Nat) (Hs : WalHist) (w : WalAbs) :
    walRestRepAt a i Hs w ⊢ ⌜∃ σ, w.contents? = some σ ∧ walReadFacts σ⌝ ∗ walRestRepAt a i Hs w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  iintro Hrep
  icases walRestRepAt_abs a i Hs _ $$ Hrep with ⟨%hwa, Hrep⟩
  icases walRestRepAt_read a i Hs _ $$ Hrep with ⟨%hrd, Hrep⟩
  iunfold walRestRepAt at Hrep
  icases Hrep with ⟨%σ, %id, %cid, HK, %h⟩
  icases walFilesK_restOk a id cid i σ Hs false hrd.1 $$ HK with ⟨%hok, HK⟩
  isplitr
  · ipureintro
    obtain ⟨σ', hr⟩ := Option.isSome_iff_exists.1 hrd.2
    obtain ⟨md', he⟩ := hwa
    refine ⟨σ', ?_, ?_⟩
    · rw [he]; exact Robust.walAbsOfHist_contents md' Hs.length hrd.1 hr
    · have hf := hok.2.1 Hs.length (Nat.le_refl _) (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte, List.take_length] at hf
      exact walReadFacts_of_read hr hf.2.2.2.1 hf.2.1
  iunfold walRestRepAt
  iexists σ, id, cid
  iframe HK
  ipureintro; exact h

/-- I-R. Equality of the model images identifies the actual records because each side
comes from a well-formed read. -/
theorem walRestW_pins (ℓ : WalU.WalLoc) (cl : Cluster) (w : WalAbs) (d : DA)
    (x : DiskImage) (m : Perennial.EtcdGrove.Skel.Model.MemberDur skelP)
    (hs : walSavedAbs w) (hm : recover skelP (walOf w) (dataAOf d) = some m)
    (hx : recRelSkel (.image x) m) (hf : walReadFacts x.σ) :
    WalU.walRestW (GF := GF) ℓ w ⊢ ⌜w.contents? = some x.σ⌝ ∗ WalU.walRestW ℓ w := by
  unfold WalU.walRestW
  iintro ⟨%a, Har, Hrep⟩
  icases (walRestRep_at (GF := GF) a w hs).1 $$ Hrep with ⟨%i, %Hs, Hrep⟩
  icases walRestRepAt_facts a i Hs w $$ Hrep with ⟨%hr, Hrep⟩
  isplitr
  · ipureintro
    obtain ⟨σ, he, hf'⟩ := hr
    have h := protoRel_skelK (GF := GF) cl w d m hm
    rw [he] at h
    obtain ⟨D, hd⟩ := h x.S
    change m = .image (rsOf σ) (dataOf D) at hd
    rw [hd] at hx
    rw [recRelSkel_pins hx hf hf']
    exact he
  iexists a
  iframe Har
  iapply (walRestRep_at (GF := GF) a w hs).2
  iexists i, Hs
  iexact Hrep

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
