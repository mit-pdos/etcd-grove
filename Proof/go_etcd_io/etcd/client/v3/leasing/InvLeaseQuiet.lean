/-
`leaseQuiet pfx k a b`: etcd changed the key `k` at no revision in `(a, b]` at which its lease record
`pfx ++ k` was there. It is what a leasing client needs of the other writers and of its own earlier
writes, per key and only up to a revision that etcd reached: `LeasingProtocol` (`InvLeasingModel`)
speaks of every revision to come, and names one writer for all the keys a revision wrote.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.leasing.InvLeasingModel

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

variable {GF : BundledGFunctors}
variable [EM : EtcdModel GF]

/-- **No revision in `(a, b]` changed `k` while its lease record was there** (in the state before the
change). Persistent; nothing if `b ≤ a`. -/
def leaseQuiet (pfx k : GoString) (a b : w64) : IProp GF :=
  iprop(∃ st : Int → List EtcdKv,
    □ (∀ r : w64, ⌜sint.Z a ≤ sint.Z r ∧ sint.Z r ≤ sint.Z b⌝ -∗
      etcdState r ([] : GoString) (st (sint.Z r))) ∗
    ⌜(∀ z : Int, sint.Z a ≤ z → z ≤ sint.Z b → EtcdStateWf [] (st z)) ∧
      ∀ z : Int, sint.Z a < z → z ≤ sint.Z b → kvOf (st (z - 1)) k ≠ kvOf (st z) k →
        kvOf (st (z - 1)) (pfx ++ k) = none⌝)

instance leaseQuiet_persistent (pfx k : GoString) (a b : w64) :
    Persistent (leaseQuiet (GF := GF) pfx k a b) := by
  unfold leaseQuiet; infer_instance

/-- **A leased value is stable**: quiet on `(a, b]`, and the lease record at `b` was created by `a`:
it was there at `a` too, and `k`'s record at `b` is the one at `a`. -/
theorem leaseQuiet_stable (pfx k : GoString) (a b : w64) (sa sb : List EtcdKv) (lb : EtcdKv)
    (hab : sint.Z a ≤ sint.Z b) (hlb : kvOf sb (pfx ++ k) = some lb)
    (hc : sint.Z lb.createRev ≤ sint.Z a) :
    leaseQuiet (GF := GF) pfx k a b ∗ etcdState a [] sa ∗ etcdState b [] sb ⊢
      ⌜(∃ la, kvOf sa (pfx ++ k) = some la) ∧ kvOf sb k = kvOf sa k⌝ := by
  unfold leaseQuiet
  iintro ⟨⟨%st, #Hst, %Hwf, %Hq⟩, Ha, Hb⟩
  ihave Ha' := Hst $$ %a %(⟨Int.le_refl _, hab⟩)
  ihave %Hsa := etcdState_agree a [] sa _ $$ [$Ha $Ha']
  ihave Hb' := Hst $$ %b %(⟨hab, Int.le_refl _⟩)
  ihave %Hsb := etcdState_agree b [] sb _ $$ [$Hb $Hb']
  subst Hsa Hsb
  ihave %Hl : ⌜∀ z : Int, sint.Z a ≤ z → z ≤ sint.Z b →
      ∃ l, kvOf (st z) (pfx ++ k) = some l⌝ $$ []
  · refine pure_forall_intro fun z => ?_
    by_cases hz : sint.Z a ≤ z ∧ z ≤ sint.Z b
    · have hzr : sint.Z (W64 z) = z := by word
      iintro ⟨⟨#Hst, -⟩, -⟩
      ihave Hz := Hst $$ %(W64 z) %(by rw [hzr]; exact hz)
      ihave Hb := Hst $$ %b %(⟨hab, Int.le_refl _⟩)
      ihave %H := etcdState_create_persist b (W64 z) [] _ _ $$ [$Hb $Hz]
      ipureintro
      intro _ _
      obtain ⟨hm, hk⟩ := kvOf_mem hlb
      obtain ⟨v', hv', hk', -⟩ := H lb hm (by rw [hzr]; omega) (by rw [hzr]; exact hz.2)
      rw [hzr] at hv'
      exact ⟨v', by rw [← hk, ← hk']; exact kvOf_of_mem _ _ (Hwf z hz.1 hz.2) hv'⟩
    · iintro _
      ipureintro; intro h1 h2; exact absurd ⟨h1, h2⟩ hz
  ipureintro
  refine ⟨Hl _ (Int.le_refl _) hab, ?_⟩
  have key : ∀ n : Nat, sint.Z a + n ≤ sint.Z b →
      kvOf (st (sint.Z a + n)) k = kvOf (st (sint.Z a)) k := by
    intro n
    induction n with
    | zero => intro _; rw [show sint.Z a + ((0 : Nat) : Int) = sint.Z a by omega]
    | succ n ih =>
      intro hn
      have hcast : sint.Z a + ((n + 1 : Nat) : Int) = sint.Z a + n + 1 := by push_cast; omega
      rw [hcast] at hn ⊢
      rw [← ih (by omega)]
      apply Classical.byContradiction
      intro hne
      have h := Hq (sint.Z a + n + 1) (by omega) hn (by
        rw [show sint.Z a + (n : Int) + 1 - 1 = sint.Z a + n by omega]; exact Ne.symm hne)
      rw [show sint.Z a + (n : Int) + 1 - 1 = sint.Z a + n by omega] at h
      obtain ⟨l, hl⟩ := Hl (sint.Z a + n) (by omega) (by omega)
      rw [h] at hl; cases hl
  have h := key (sint.Z b - sint.Z a).toNat (by omega)
  rwa [show sint.Z a + ((sint.Z b - sint.Z a).toNat : Int) = sint.Z b by omega] at h

/-- Quiet on a part of the revisions. -/
theorem leaseQuiet_mono (pfx k : GoString) (a b a' b' : w64) (ha : sint.Z a ≤ sint.Z a')
    (hb : sint.Z b' ≤ sint.Z b) :
    leaseQuiet (GF := GF) pfx k a b ⊢ leaseQuiet pfx k a' b' := by
  unfold leaseQuiet
  iintro ⟨%st, #Hst, %Hwf, %Hq⟩
  iexists st
  isplitl []
  · imodintro
    iintro %r %hr
    iapply Hst $$ %r %(⟨by omega, by omega⟩)
  ipureintro
  exact ⟨fun z h1 h2 => Hwf z (by omega) (by omega), fun z h1 h2 => Hq z (by omega) (by omega)⟩

/-- Quiet on `(a, b]` and on `(b, c]`: on `(a, c]`. -/
theorem leaseQuiet_trans (pfx k : GoString) (a b c : w64) (hab : sint.Z a ≤ sint.Z b)
    (hbc : sint.Z b ≤ sint.Z c) :
    leaseQuiet (GF := GF) pfx k a b ∗ leaseQuiet pfx k b c ⊢ leaseQuiet pfx k a c := by
  unfold leaseQuiet
  iintro ⟨⟨%s1, #H1, %Hwf1, %Hq1⟩, ⟨%s2, #H2, %Hwf2, %Hq2⟩⟩
  ihave Hb1 := H1 $$ %b %(⟨hab, Int.le_refl _⟩)
  ihave Hb2 := H2 $$ %b %(⟨Int.le_refl _, hbc⟩)
  ihave %He := etcdState_agree b [] (s1 (sint.Z b)) (s2 (sint.Z b)) $$ [$Hb1 $Hb2]
  iexists (fun z => if z ≤ sint.Z b then s1 z else s2 z)
  isplitl []
  · imodintro
    iintro %r %hr
    by_cases h : sint.Z r ≤ sint.Z b
    · simp only [h, ↓reduceIte]
      iapply H1 $$ %r %(⟨hr.1, h⟩)
    · simp only [h, ↓reduceIte]
      iapply H2 $$ %r %(⟨by omega, hr.2⟩)
  ipureintro
  refine ⟨fun z h1 h2 => ?_, fun z h1 h2 => ?_⟩
  · by_cases h : z ≤ sint.Z b
    · simp only [h, ↓reduceIte]; exact Hwf1 z h1 h
    · simp only [h, ↓reduceIte]; exact Hwf2 z (by omega) h2
  · by_cases h : z ≤ sint.Z b
    · have h' : z - 1 ≤ sint.Z b := by omega
      simp only [h, h', ↓reduceIte]; exact Hq1 z h1 h
    · have h3 : (if z - 1 ≤ sint.Z b then s1 (z - 1) else s2 (z - 1)) = s2 (z - 1) := by
        by_cases h' : z - 1 ≤ sint.Z b
        · have : z - 1 = sint.Z b := by omega
          simp only [this, Int.le_refl, ↓reduceIte]; exact He
        · simp only [h', ↓reduceIte]
      simp only [h, ↓reduceIte, h3]
      exact Hq2 z (by omega) h2

/-- **From the protocol**: under `LeasingProtocol`, `k` is quiet on `(a, b]` if its lease's holder did
not change it there (it may have written other keys). -/
theorem leaseQuiet_of_protocol (pfx k : GoString) (h : LeasingHist) (a b : w64)
    (hk : LeasingDataKey pfx k) (ha : 0 ≤ sint.Z a)
    (hq : ∀ z : Int, sint.Z a < z → z ≤ sint.Z b → ∀ lv, kvOf (h.st (z - 1)) (pfx ++ k) = some lv →
      h.writer z = lv.lease → kvOf (h.st (z - 1)) k = kvOf (h.st z) k) :
    LeasingProtocol (GF := GF) pfx h ⊢ leaseQuiet pfx k a b := by
  unfold LeasingProtocol leaseQuiet
  iintro ⟨#Hst, %Hwf, %Hstep⟩
  iexists h.st
  isplitl []
  · imodintro
    iintro %r %hr
    iapply Hst $$ %r %(by omega)
  ipureintro
  have hb : sint.Z b < 2 ^ 63 := by word
  refine ⟨fun z h1 h2 => Hwf z (by omega) (by omega), fun z h1 h2 hne => ?_⟩
  cases hl : kvOf (h.st (z - 1)) (pfx ++ k) with
  | none => rfl
  | some lv =>
    exact absurd (hq z h1 h2 lv hl ((Hstep z (by omega) (by omega)).1 k hk hne lv hl).2) hne

end EtcdGrove
end Perennial
