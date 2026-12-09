/-
The sort of a lessor's leases by expiry (`sort.Sort(leasesByExpiry(ls))`, in `Leases` and `Promote`):
`leasesByExpiry` over a slice of the lessor's leases is a `sorterAnySpec` that permutes them
(`Less` reads the clock, with the level-0 token, so no order is stated); and the persistent facts
of the lock's lease map, read off a list of its pairs. Moved out of `lessor__Leases.lean`
(prove-ps2-promote, 2026-11-21) so that `Promote`'s proof applies them too.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasesByExpiry__Len
public import Spec.go_etcd_io.etcd.server.v3.lease.leasesByExpiry__Less
public import Spec.go_etcd_io.etcd.server.v3.lease.leasesByExpiry__Swap
public import Spec.sort.SortAnyLess
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.PromoteFloor

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- What `leasesByExpiry`, a sorter over the slice `sl`, holds: the pointers of `l`, a permutation
of `ls0`, and the level-0 token of the leases' pools (for `Less`'s `Remaining()`). -/
def lease.sorterR (sl : GoSlice) (ls0 : List (Loc × w64)) (l : List (Loc × w64)) : IProp GF :=
  iprop(sl ↦* l.map Prod.fst ∗ levelTok leaseLvl ∗ ⌜l.Perm ls0⌝)

section clock
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- No share of any lease's expiry lent (`Less`'s list at `oe := fun _ => none`). -/
theorem lease.expiryFrag_none_list (l : List Loc) :
    ⊢ ([∗list] k ↦ x ∈ l, expiryFrag (GF := GF) x
      ((fun _ : Nat => (none : Option (DFrac × _root_.Perennial.time.Time))) k)) := by
  have key : □ (True : IProp GF) ⊢ [∗list] k ↦ x ∈ l, expiryFrag (GF := GF) x
      ((fun _ : Nat => (none : Option (DFrac × _root_.Perennial.time.Time))) k) := by
    apply BigSepL.bigSepL_intro
    intro k x _
    simp only [expiryFrag]
    exact intuitionistically_elim
  iintro
  iapply key
  imodintro
  itrivial

/-- `leasesByExpiry` over the slice `sl` permutes the (pointer, id) list `ls0` of leases. -/
theorem lease.sorter_byExpiry
    (hLen : lease.leasesByExpiry.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.leasesByExpiry.Swap.spec (GF := GF) (hG := hG))
    (γl : GName) (sl : GoSlice) (ls0 : List (Loc × w64)) (hb : threadBound GF ≤ 2 ^ 30 - 1) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      ([∗list] p ∈ ls0.map Prod.fst, isLeaseObj γl p) ⊢
      sorterAnySpec (interface.mk leasesByExpiry.ty #sl) (lease.sorterR sl ls0) := by
  iintro ⟨#Hpkg, #Hls⟩
  unfold sorterAnySpec lease.sorterR
  isplitr
  · imodintro
    iintro %l
    iintro !> %Φ ⟨Hs, Ht, %Hp⟩ HΦ
    wp_apply (hLen sl (l.map Prod.fst) (DFrac.own 1)) $$ [$Hs] as Hs
    rw [List.length_map]
    iapply HΦ
    iframe
    ipureintro; exact Hp
  isplitr
  · imodintro
    iintro %l %i %j %a %b %Hij
    iintro !> %Φ ⟨Hs, Ht, %Hp⟩ HΦ
    obtain ⟨hi, hj, ha, hb'⟩ := Hij
    ihave #Hl : [∗list] p ∈ l.map Prod.fst, isLeaseObj (GF := GF) γl p $$ [Hls]
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (Φ := fun p => isLeaseObj (GF := GF) γl p)
        (Hp.map Prod.fst)).2
      iexact Hls
    ihave Hnone := lease.expiryFrag_none_list (GF := GF) (l.map Prod.fst)
    imod (machineClockLb_min (L := hG.goose_localGS)) with #Hmin0
    wp_apply (hLess γl sl (l.map Prod.fst) (DFrac.own 1) i j a.1 b.1 (fun _ => none) clockMinReading)
      $$ [$Hs $Hl $Ht $Hnone $Hmin0] as %r ⟨Hs, Ht, -, -⟩
    · ipureintro
      refine ⟨hb, hi, hj, ?_, ?_⟩
      · rw [List.getElem?_map, ha]; rfl
      · rw [List.getElem?_map, hb']; rfl
    iapply HΦ
    iframe
    ipureintro; exact Hp
  imodintro
  iintro %l %i %j %a %b %Hij
  iintro !> %Φ ⟨Hs, Ht, %Hp⟩ HΦ
  obtain ⟨hi, hj, ha, hb'⟩ := Hij
  have hp : l.Perm ((l.set (sint.nat i) b).set (sint.nat j) a) :=
    slices.swap_perm l (sint.nat j) (sint.nat i) b a hb' ha
  wp_apply (hSwap sl (l.map Prod.fst) i j a.1 b.1) $$ [$Hs] as Hs
  · ipureintro
    refine ⟨hi, hj, ?_, ?_⟩
    · rw [List.getElem?_map, ha]; rfl
    · rw [List.getElem?_map, hb']; rfl
  iapply HΦ
  rw [List.map_set, List.map_set]
  iframe Hs Ht
  ipureintro; exact hp.symm.trans Hp

/-! ### The keyed sorter (lease timing stage B, §2.2; #90 r13 (e) (1))

`Promote` lends each lease's lessor share of `expiry` (at `E id`, a fraction `q` of it) to the sort. With the clock
under S3 (`xS3`), the deployment premise `leasesNoExpiry` false, and every lease's expiry monotonic with a
non-negative key `ext' + s` (`s`: `time`'s `startNano`), `Less`'s answers order the keys up to the gap between its
two readings (`less_keys`): the sorter is `sorterGapSpec`'s `some g` arm, `g.clk` the machine's clock, `g.key` the
monotonic expiry. -/

/-- The sorter's state, with the shares `q` of the leases' expiries at `E id` (by id). -/
def lease.sorterRE (sl : GoSlice) (ls0 : List (Loc × w64)) (q : DFrac) (E : w64 → _root_.Perennial.time.Time)
    (l : List (Loc × w64)) : IProp GF :=
  iprop(sl ↦* l.map Prod.fst ∗ levelTok leaseLvl ∗ ⌜l.Perm ls0⌝ ∗
    [∗list] p ∈ l, lsF go!"expiry" p.1 ↦{q} E p.2)

/-- A lease's key: its expiry's monotonic value (`ext' + s`, `s` `time`'s `startNano`). -/
def lease.expiryKey (s : w64) (E : w64 → _root_.Perennial.time.Time) (p : Loc × w64) : Int :=
  sint.Z (E p.2).ext' + sint.Z s

/-- The clock bound the sort threads: the machine's clock has reached `t`. -/
def lease.clkAt (t : Int) : IProp GF :=
  iprop(∃ m : w64, machineClockLb m ∗ ⌜t ≤ sint.Z m⌝)

/-- The premise of the keyed sort, at the caller's bound `T0`. -/
def lease.expiryGap (s : w64) (E : w64 → _root_.Perennial.time.Time) (T0 : Int) :
    sort.GapLess GF (Loc × w64) :=
  { clk := lease.clkAt, key := lease.expiryKey s E, T0 := T0 }

/-- The lent shares, by index (what `Less` takes). -/
def lease.oeOf (q : DFrac) (E : w64 → _root_.Perennial.time.Time) (l : List (Loc × w64)) (k : Nat) :
    Option (DFrac × _root_.Perennial.time.Time) :=
  (l[k]?).map (fun p => (q, E p.2))

theorem lease.expiry_to_frags (q : DFrac) (E : w64 → _root_.Perennial.time.Time) (l : List (Loc × w64)) :
    ([∗list] p ∈ l, lsF go!"expiry" p.1 ↦{q} E p.2) ⊢
      [∗list] k ↦ x ∈ l.map Prod.fst, expiryFrag (GF := GF) x (lease.oeOf q E l k) := by
  rw [BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono
  intro k x hk
  simp only [lease.oeOf, hk, Option.map_some, expiryFrag]
  exact .rfl

theorem lease.expiry_of_frags (q : DFrac) (E : w64 → _root_.Perennial.time.Time) (l : List (Loc × w64)) :
    ([∗list] k ↦ x ∈ l.map Prod.fst, expiryFrag (GF := GF) x (lease.oeOf q E l k)) ⊢
      [∗list] p ∈ l, lsF go!"expiry" p.1 ↦{q} E p.2 := by
  rw [BigSepL.bigSepL_map]
  apply BigSepL.bigSepL_mono
  intro k x hk
  simp only [lease.oeOf, hk, Option.map_some, expiryFrag]
  exact .rfl

/-- **`leasesByExpiry`, keyed** (`sorterGapSpec`'s `some g` arm): over the leases `ls0`, with the shares `q` of their
expiries `E` lent, under S3, without the premise `leasesNoExpiry`, every expiry monotonic with a non-negative key. -/
theorem lease.sorter_byExpiryGap
    (hLen : lease.leasesByExpiry.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.leasesByExpiry.Swap.spec (GF := GF) (hG := hG))
    (γl : GName) (sl : GoSlice) (ls0 : List (Loc × w64)) (hb : threadBound GF ≤ 2 ^ 30 - 1)
    (q : DFrac) (E : w64 → _root_.Perennial.time.Time) (s : w64) (T0 : Int)
    (hne : ¬ leasesNoExpiry) (hS3 : xS3)
    (hE : ∀ p ∈ ls0, (E p.2).hasMono = true ∧ 0 ≤ lease.expiryKey s E p) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      ([∗list] p ∈ ls0.map Prod.fst, isLeaseObj γl p) ∗
      globalAddr _root_.Perennial.time.startNano ↦□ s ⊢
      sorterGapSpec (interface.mk leasesByExpiry.ty #sl) (lease.sorterRE sl ls0 q E)
        (some (lease.expiryGap s E T0)) := by
  iintro ⟨#Hpkg, #Hls, #Hs0⟩
  unfold sorterGapSpec lease.sorterRE
  isplitr
  · imodintro
    iintro %l
    iintro !> %Φ ⟨Hs, Ht, %Hp, Hex⟩ HΦ
    wp_apply (hLen sl (l.map Prod.fst) (DFrac.own 1)) $$ [$Hs] as Hs
    rw [List.length_map]
    iapply HΦ
    iframe
    ipureintro; exact Hp
  isplitr
  · imodintro
    iintro %l %i %j %a %b %t %Hij
    iintro !> %Φ ⟨⟨Hs, Ht, %Hp, Hex⟩, Hclk⟩ HΦ
    obtain ⟨hi, hj, ha, hb'⟩ := Hij
    simp only [lease.expiryGap, lease.clkAt]
    icases Hclk with ⟨%m, #Hm, %Htm⟩
    ihave #Hl : [∗list] p ∈ l.map Prod.fst, isLeaseObj (GF := GF) γl p $$ [Hls]
    · iapply (BigSepL.bigSepL_perm (PROP := IProp GF) (Φ := fun p => isLeaseObj (GF := GF) γl p)
        (Hp.map Prod.fst)).2
      iexact Hls
    ihave Hex := lease.expiry_to_frags (GF := GF) q E l $$ Hex
    wp_apply (hLess γl sl (l.map Prod.fst) (DFrac.own 1) i j a.1 b.1 (lease.oeOf q E l) m)
      $$ [$Hs $Hl $Ht $Hex $Hm] as %r ⟨Hs, Ht, Hex, %ea, %eb, %Hea, %Heb, Hans⟩
    · ipureintro
      refine ⟨hb, hi, hj, ?_, ?_⟩
      · rw [List.getElem?_map, ha]; rfl
      · rw [List.getElem?_map, hb']; rfl
    ihave Hex := lease.expiry_of_frags (GF := GF) q E l $$ Hex
    have hea : ea = E a.2 := (Hea (q, E a.2) (by simp only [lease.oeOf, ha, Option.map_some])).symm
    have heb : eb = E b.2 := (Heb (q, E b.2) (by simp only [lease.oeOf, hb', Option.map_some])).symm
    subst hea heb
    icases Hans with (%Hne | ⟨%sa, %sb, %u, %v, %da, %db, #Hsa, #Hsb, #Hv, %H⟩)
    · exact absurd Hne hne
    icombine Hs0 Hsa gives %Ea
    icombine Hs0 Hsb gives %Eb
    subst Ea Eb
    obtain ⟨htu, huv, hr, hda, hdb⟩ := H
    have hma : a ∈ ls0 := Hp.mem_iff.1 (List.mem_of_getElem? ha)
    have hmb : b ∈ ls0 := Hp.mem_iff.1 (List.mem_of_getElem? hb')
    obtain ⟨hma1, hma2⟩ := hE a hma
    obtain ⟨hmb1, hmb2⟩ := hE b hmb
    have hda' := hda hS3 hma1
    have hdb' := hdb hS3 hmb1
    simp only [lease.expiryKey] at hma2 hmb2
    have hu := sint_range64 u
    have hv := sint_range64 v
    have hxa : sint.Z da = sint.Z (E a.2).ext' + sint.Z s - sint.Z u := by
      rw [hda']; simp only [minI64]; omega
    have hxb : sint.Z db = sint.Z (E b.2).ext' + sint.Z s - sint.Z v := by
      rw [hdb']; simp only [minI64]; omega
    have hk := less_keys (Ka := sint.Z (E a.2).ext' + sint.Z s) (Kb := sint.Z (E b.2).ext' + sint.Z s) huv
    iapply HΦ
    iframe
    isplitr
    · ipureintro; exact Hp
    iexists sint.Z u, sint.Z v
    isplitr
    · iexists v; iframe Hv; ipureintro; exact Int.le_refl _
    ipureintro
    refine ⟨Int.le_trans Htm htu, huv, ?_, ?_⟩
    · intro hrt
      simp only [lease.expiryKey]
      apply hk.1
      rw [← hxa, ← hxb]
      rw [hrt] at hr
      exact of_decide_eq_true hr.symm
    · intro hrf
      simp only [lease.expiryKey]
      apply hk.2
      rw [← hxa, ← hxb]
      rw [hrf] at hr
      exact of_decide_eq_false hr.symm
  imodintro
  iintro %l %i %j %a %b %Hij
  iintro !> %Φ ⟨Hs, Ht, %Hp, Hex⟩ HΦ
  obtain ⟨hi, hj, ha, hb'⟩ := Hij
  have hp : l.Perm ((l.set (sint.nat i) b).set (sint.nat j) a) :=
    slices.swap_perm l (sint.nat j) (sint.nat i) b a hb' ha
  wp_apply (hSwap sl (l.map Prod.fst) i j a.1 b.1) $$ [$Hs] as Hs
  · ipureintro
    refine ⟨hi, hj, ?_, ?_⟩
    · rw [List.getElem?_map, ha]; rfl
    · rw [List.getElem?_map, hb']; rfl
  iapply HΦ
  rw [List.map_set, List.map_set]
  iframe Hs Ht
  isplitr
  · ipureintro; exact hp.symm.trans Hp
  iapply (BigSepL.bigSepL_perm (PROP := IProp GF)
    (Φ := fun (p : Loc × w64) => iprop(lsF go!"expiry" p.1 ↦{q} E p.2)) hp).1
  iexact Hex

end clock

/-- The `ID` facts of the lock's `leaseMeta`s (persistent). -/
theorem lease.leaseMeta_ids (γl : GName) (M : GMap w64 Loc) (q : Qp) :
    ([∗map] id ↦ l ∈ M, leaseMeta (GF := GF) γl id l q) ⊢
      ([∗map] id ↦ l ∈ M, leaseMeta γl id l q) ∗ [∗map] id ↦ l ∈ M, lsF go!"ID" l ↦□ id := by
  rw [← BigSepM.bigSepM_sep_eq]
  apply BigSepM.bigSepM_mono
  intro k v _
  iintro H
  iunfold leaseMeta at H
  icases H with ⟨#Hid, Ht, Hc, Hr, He, #Hg⟩
  isplitl [Ht Hc Hr He]
  · iunfold leaseMeta; iframe Hid Hg Ht Hc Hr He
  iexact Hid

/-- A persistent map's facts, for a list of its pairs. -/
theorem lease.bigSepM_pairs {P : w64 → Loc → IProp GF} [∀ k v, Persistent (P k v)]
    (M : GMap w64 Loc) (ls : List (Loc × w64))
    (h : ∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ M.lookup id = some l) :
    ([∗map] id ↦ l ∈ M, P id l) ⊢ [∗list] x ∈ ls, P x.2 x.1 := by
  iintro #H
  have key : □ ([∗map] id ↦ l ∈ M, P id l) ⊢ [∗list] x ∈ ls, P x.2 x.1 := by
    apply BigSepL.bigSepL_intro
    intro k x hk
    refine intuitionistically_elim.trans ?_
    exact BigSepM.bigSepM_lookup ((h x.2 x.1).1 (List.mem_of_getElem? hk))
  iapply key
  imodintro
  iexact H

end lemmas

end EtcdGrove
end Perennial
