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

/-- **`leasesByExpiry` over the lent expiries, unkeyed** (`sorterGapSpec`'s `none` arm, at `sorterRE`): `Less`
answers anything (it lends nothing to `Remaining`), `Swap` permutes the lent shares with the pointers. -/
theorem lease.sorter_byExpiryRE
    (hLen : lease.leasesByExpiry.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.leasesByExpiry.Swap.spec (GF := GF) (hG := hG))
    (γl : GName) (sl : GoSlice) (ls0 : List (Loc × w64)) (hb : threadBound GF ≤ 2 ^ 30 - 1)
    (q : DFrac) (E : w64 → _root_.Perennial.time.Time) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      ([∗list] p ∈ ls0.map Prod.fst, isLeaseObj γl p) ⊢
      sorterAnySpec (interface.mk leasesByExpiry.ty #sl) (lease.sorterRE sl ls0 q E) := by
  iintro ⟨#Hpkg, #Hls⟩
  unfold sorterAnySpec lease.sorterRE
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
    iintro %l %i %j %a %b %Hij
    iintro !> %Φ ⟨Hs, Ht, %Hp, Hex⟩ HΦ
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

/-- The sorter is persistent in either arm. -/
instance lease.sorterGapSpec_persistent {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF)
    (G : Option (sort.GapLess GF E)) : Persistent (sorterGapSpec x R G) := by
  cases G <;> unfold sorterGapSpec <;> infer_instance

/-! ### `Promote`'s sort: one sorter state, the premise decided classically (#90 r16) -/

/-- **The keyed sort's premises** (`sorter_byExpiryGap`'s): the deployment premise `leasesNoExpiry` false, the clock
under S3, and every lent expiry monotonic with a positive key at most `T0 + pileB` (the second loop's `pileRange`). -/
def lease.promoteSortC (ls : List (Loc × w64)) (s : w64) (E : w64 → _root_.Perennial.time.Time) (T0 : Int) : Prop :=
  ¬ leasesNoExpiry ∧ xS3 ∧
    ∀ p ∈ ls, (E p.2).hasMono = true ∧ 0 < lease.expiryKey s E p ∧ lease.expiryKey s E p ≤ T0 + pileB

open Classical in
/-- `Promote`'s sort premise: keyed when `promoteSortC` holds, none otherwise. -/
noncomputable def lease.promoteSortG (ls : List (Loc × w64)) (s : w64) (E : w64 → _root_.Perennial.time.Time)
    (T0 : Int) : Option (sort.GapLess GF (Loc × w64)) :=
  if lease.promoteSortC ls s E T0 then some (lease.expiryGap s E T0) else none

/-- **`Promote`'s sorter**, either arm, over one state `sorterRE`. -/
theorem lease.sorter_promote
    (hLen : lease.leasesByExpiry.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.leasesByExpiry.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.leasesByExpiry.Swap.spec (GF := GF) (hG := hG))
    (γl : GName) (sl : GoSlice) (ls0 : List (Loc × w64)) (hb : threadBound GF ≤ 2 ^ 30 - 1)
    (q : DFrac) (E : w64 → _root_.Perennial.time.Time) (s : w64) (T0 : Int) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      ([∗list] p ∈ ls0.map Prod.fst, isLeaseObj γl p) ∗
      globalAddr _root_.Perennial.time.startNano ↦□ s ⊢
      sorterGapSpec (interface.mk leasesByExpiry.ty #sl) (lease.sorterRE sl ls0 q E)
        (lease.promoteSortG (GF := GF) ls0 s E T0) := by
  iintro ⟨#Hpkg, #Hls, #Hs0⟩
  by_cases hC : lease.promoteSortC ls0 s E T0
  · rw [lease.promoteSortG, if_pos hC]
    iapply (lease.sorter_byExpiryGap hLen hLess hSwap γl sl ls0 hb q E s T0 hC.1 hC.2.1
      (fun p hp => ⟨(hC.2.2 p hp).1, Int.le_of_lt (hC.2.2 p hp).2.1⟩))
    iframe Hpkg Hls Hs0
  · rw [lease.promoteSortG, if_neg hC]
    iapply (lease.sorter_byExpiryRE hLen hLess hSwap γl sl ls0 hb q E)
    iframe Hpkg Hls

/-- **What `Promote` gives its sort at the start**, either arm: the length bound, and a bound `m` of the clock at
`T0 = m`. -/
theorem lease.sortStart_promote (ls0 : List (Loc × w64)) (s : w64) (E : w64 → _root_.Perennial.time.Time) (m : w64)
    (hlen : ls0.length ≤ 2 ^ 62) :
    machineClockLb m ⊢ sortGapStart (lease.promoteSortG (GF := GF) ls0 s E (sint.Z m)) ls0 := by
  iintro #Hm
  by_cases hC : lease.promoteSortC ls0 s E (sint.Z m)
  · rw [lease.promoteSortG, if_pos hC]
    simp only [sortGapStart, lease.expiryGap, lease.clkAt]
    isplitr
    · ipureintro; exact hlen
    iexists m
    iframe Hm
    ipureintro; exact Int.le_refl _
  · rw [lease.promoteSortG, if_neg hC]
    simp only [sortGapStart]
    ipureintro; exact hlen

end clock

/-- The lent expiries' list at another function agreeing on its ids. -/
theorem lease.expiry_list_congr (q : DFrac) (E E' : w64 → _root_.Perennial.time.Time) (ls : List (Loc × w64))
    (h : ∀ p ∈ ls, E' p.2 = E p.2) :
    ([∗list] p ∈ ls, (lsF go!"expiry" p.1 ↦{q} E p.2 : IProp GF)) ⊢
      [∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{q} E' p.2 := by
  apply BigSepL.bigSepL_mono
  intro k x hk
  rw [h x (List.mem_of_getElem? hk)]
  all_goals exact .rfl

/-- **The lessor's halves of the leases' expiries, lent** (`Promote`'s sort, §2.2): from the lock's `leaseMeta`s
over the map `M`, listed by `ls` (its pairs, ids distinct), each lease's half of `expiry` at `E id`, and the
way back. -/
theorem lease.leaseMeta_lend (γl : GName) (ls : List (Loc × w64)) : ∀ (M : GMap w64 Loc),
    (ls.map Prod.snd).Nodup → (∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ M.lookup id = some l) →
    ([∗map] id ↦ l ∈ M, leaseMeta (GF := GF) γl id l 1) ⊢
      ∃ E : w64 → _root_.Perennial.time.Time,
        ([∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
        (([∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) -∗
          [∗map] id ↦ l ∈ M, leaseMeta γl id l 1) := by
  induction ls with
  | nil =>
    intro M _ _
    iintro H
    iexists (fun _ => (⟨W64 0, W64 0, null⟩ : _root_.Perennial.time.Time))
    isplitr
    · iapply (BigSepL.bigSepL_nil_intro (P := (iprop(True) : IProp GF))); itrivial
    iintro -
    iexact H
  | cons p rest ih =>
    intro M hnd hp
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    have hM : M.lookup p.2 = some p.1 := (hp p.2 p.1).1 List.mem_cons_self
    have hp' : ∀ (id : w64) (l : Loc), (l, id) ∈ rest ↔ (M.delete p.2).lookup id = some l := by
      intro id l
      constructor
      · intro hm
        have hne : p.2 ≠ id := by
          intro h
          apply hnot
          rw [h]
          exact List.mem_map_of_mem (f := Prod.snd) hm
        show (if p.2 = id then none else M.lookup id) = some l
        rw [if_neg hne]
        exact (hp id l).1 (List.mem_cons_of_mem _ hm)
      · intro h
        change (if p.2 = id then none else M.lookup id) = some l at h
        split at h
        · cases h
        · rename_i hne
          rcases List.mem_cons.1 ((hp id l).2 h) with he | hm
          · exact absurd (congrArg Prod.snd he).symm hne
          · exact hm
    iintro H
    icases (BigSepM.bigSepM_delete (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).1 $$ H with ⟨Hp, H⟩
    icases (ih (M.delete p.2) hnd' hp') $$ H with ⟨%E, Hl, Hw⟩
    iunfold leaseMeta at Hp
    icases Hp with ⟨#HID, Ht, Hc, Hr, ⟨%e, %oa, Hexp, Han, Hxe⟩, #Hg⟩
    have hE' : ∀ q ∈ rest, (fun id => if id = p.2 then e else E id) q.2 = E q.2 := by
      intro q hq
      have hne : q.2 ≠ p.2 := by
        intro h
        apply hnot
        rw [← h]
        exact List.mem_map_of_mem (f := Prod.snd) hq
      simp only [if_neg hne]
    iexists (fun id => if id = p.2 then e else E id)
    isplitl [Hexp Hl]
    · ihave Hl := lease.expiry_list_congr (GF := GF) (DFrac.own (1 : Qp).half) E
        (fun id => if id = p.2 then e else E id) rest hE' $$ Hl
      ihave Hexp : lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} (if p.2 = p.2 then e else E p.2) $$ [Hexp]
      · rw [if_pos rfl]; iexact Hexp
      iapply (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) => iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} (if x.2 = p.2 then e else E x.2))) (x := p) (xs := rest)).2
      isplitl [Hexp]
      · iexact Hexp
      iexact Hl
    iintro Hl2
    icases (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) => iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} (if x.2 = p.2 then e else E x.2))) (x := p) (xs := rest)).1 $$ Hl2 with ⟨Hexp, Hl2⟩
    ihave Hexp : lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} e $$ [Hexp]
    · rw [if_pos rfl]; iexact Hexp
    ihave Hl2 := lease.expiry_list_congr (GF := GF) (DFrac.own (1 : Qp).half)
      (fun id => if id = p.2 then e else E id) E rest (fun q hq => (hE' q hq).symm) $$ Hl2
    ihave H := Hw $$ Hl2
    iapply (BigSepM.bigSepM_delete (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).2
    iframe H
    iunfold leaseMeta
    iframe HID Hg Ht Hc Hr
    iexists e, oa
    iframe

/-- **A lease's `leaseMeta` without the lessor's half of `expiry`**, at the expiry `e` (#90 r16: what the lock keeps
while the halves are lent, `leaseMeta_lendE`; the record `xexpFrag` stays at `e`). -/
def lease.leaseMetaE (γl : GName) (id : w64) (l : Loc) (e : _root_.Perennial.time.Time) : IProp GF :=
  iprop(lsF go!"ID" l ↦□ id ∗ (∃ t : w64, lsF go!"ttl" l ↦□ t) ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c) ∗
    (∃ r : w64, lsF go!"remainingTTL" l ↦{DFrac.own 1} r) ∗
    (∃ oa : Option Clock.ClockAnchor, leaseAnchor oa ∗ xexpFrag γl id 1 (xv e)) ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l))

/-- `leaseMeta` is the lessor's half of `expiry` at some `e` and `leaseMetaE` at `e`. -/
theorem lease.leaseMeta_splitE (γl : GName) (id : w64) (l : Loc) :
    leaseMeta (GF := GF) γl id l 1 ⊣⊢
      ∃ e, lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE γl id l e := by
  unfold leaseMeta lease.leaseMetaE
  constructor
  · iintro ⟨#H1, H2, H3, H4, ⟨%e, %oa, H5, #H5a, Hx⟩, #H6⟩
    iexists e
    iframe H5 H1 H6 H2 H3 H4
    iexists oa
    iframe H5a Hx
  · iintro ⟨%e, H5, #H1, H2, H3, H4, ⟨%oa, #H5a, Hx⟩, #H6⟩
    iframe H1 H6 H2 H3 H4
    iexists e, oa
    iframe H5 H5a Hx

theorem lease.lookup_delete_ne {M : GMap w64 Loc} {i k : w64} {x : Loc}
    (hk : (M.delete i).lookup k = some x) : k ≠ i ∧ M.lookup k = some x := by
  change (if i = k then none else M.lookup k) = some x at hk
  split at hk
  · cases hk
  · rename_i hne
    exact ⟨fun h => hne h.symm, hk⟩

/-- **The lessor's halves of the leases' expiries, lent, the rest kept by id** (#90 r16; `leaseMeta_lend` with the
lock's part as a map of `leaseMetaE`s at the lent values, so that `Promote`'s second loop can take one lease's half
and part back at a time). -/
theorem lease.leaseMeta_lendE (γl : GName) (ls : List (Loc × w64)) : ∀ (M : GMap w64 Loc),
    (ls.map Prod.snd).Nodup → (∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ M.lookup id = some l) →
    ([∗map] id ↦ l ∈ M, leaseMeta (GF := GF) γl id l 1) ⊢
      ∃ E : w64 → _root_.Perennial.time.Time,
        ([∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
        [∗map] id ↦ l ∈ M, lease.leaseMetaE γl id l (E id) := by
  induction ls with
  | nil =>
    intro M _ hp
    iintro H
    iexists (fun _ => (⟨W64 0, W64 0, null⟩ : _root_.Perennial.time.Time))
    isplitr
    · iapply (BigSepL.bigSepL_nil_intro (P := (iprop(True) : IProp GF))); itrivial
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => leaseMeta (GF := GF) γl i x 1)
      (Ψ := fun i x => lease.leaseMetaE (GF := GF) γl i x ((fun _ => (⟨W64 0, W64 0, null⟩ :
        _root_.Perennial.time.Time)) i))
      (fun {k x} hk => absurd ((hp k x).2 hk) (by simp)))
    iexact H
  | cons p rest ih =>
    intro M hnd hp
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    have hM : M.lookup p.2 = some p.1 := (hp p.2 p.1).1 List.mem_cons_self
    have hp' : ∀ (id : w64) (l : Loc), (l, id) ∈ rest ↔ (M.delete p.2).lookup id = some l := by
      intro id l
      constructor
      · intro hm
        have hne : p.2 ≠ id := by
          intro h
          apply hnot
          rw [h]
          exact List.mem_map_of_mem (f := Prod.snd) hm
        show (if p.2 = id then none else M.lookup id) = some l
        rw [if_neg hne]
        exact (hp id l).1 (List.mem_cons_of_mem _ hm)
      · intro h
        obtain ⟨hne, h⟩ := lease.lookup_delete_ne h
        rcases List.mem_cons.1 ((hp id l).2 h) with he | hm
        · exact absurd (congrArg Prod.snd he) hne
        · exact hm
    iintro H
    icases (BigSepM.bigSepM_delete (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).1 $$ H with ⟨Hp, H⟩
    icases (ih (M.delete p.2) hnd' hp') $$ H with ⟨%E, Hl, Hm⟩
    icases (lease.leaseMeta_splitE (GF := GF) γl p.2 p.1).1 $$ Hp with ⟨%e, Hexp, Hpe⟩
    have hE' : ∀ q ∈ rest, (fun id => if id = p.2 then e else E id) q.2 = E q.2 := by
      intro q hq
      have hne : q.2 ≠ p.2 := by
        intro h
        apply hnot
        rw [← h]
        exact List.mem_map_of_mem (f := Prod.snd) hq
      simp only [if_neg hne]
    iexists (fun id => if id = p.2 then e else E id)
    isplitl [Hexp Hl]
    · ihave Hl := lease.expiry_list_congr (GF := GF) (DFrac.own (1 : Qp).half) E
        (fun id => if id = p.2 then e else E id) rest hE' $$ Hl
      ihave Hexp : lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} (if p.2 = p.2 then e else E p.2) $$ [Hexp]
      · rw [if_pos rfl]; iexact Hexp
      iapply (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) => iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} (if x.2 = p.2 then e else E x.2))) (x := p) (xs := rest)).2
      isplitl [Hexp]
      · iexact Hexp
      iexact Hl
    iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x
      (if i = p.2 then e else E i)) hM).2
    isplitl [Hpe]
    · rw [if_pos rfl]; iexact Hpe
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x (E i))
      (Ψ := fun i x => lease.leaseMetaE (GF := GF) γl i x (if i = p.2 then e else E i))
      (fun {k x} hk => by rw [if_neg (lease.lookup_delete_ne hk).1]))
    iexact Hm

/-- **The halves back** (`leaseMeta_lendE`'s converse, at any values `E` the halves and the parts agree on). -/
theorem lease.leaseMeta_joinE (γl : GName) (ls : List (Loc × w64)) (E : w64 → _root_.Perennial.time.Time) :
    ∀ (M : GMap w64 Loc),
    (ls.map Prod.snd).Nodup → (∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ M.lookup id = some l) →
    ([∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
      ([∗map] id ↦ l ∈ M, lease.leaseMetaE (GF := GF) γl id l (E id)) ⊢
      [∗map] id ↦ l ∈ M, leaseMeta γl id l 1 := by
  induction ls with
  | nil =>
    intro M _ hp
    iintro ⟨-, H⟩
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x (E i))
      (Ψ := fun i x => leaseMeta (GF := GF) γl i x 1)
      (fun {k x} hk => absurd ((hp k x).2 hk) (by simp)))
    iexact H
  | cons p rest ih =>
    intro M hnd hp
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    have hM : M.lookup p.2 = some p.1 := (hp p.2 p.1).1 List.mem_cons_self
    have hp' : ∀ (id : w64) (l : Loc), (l, id) ∈ rest ↔ (M.delete p.2).lookup id = some l := by
      intro id l
      constructor
      · intro hm
        have hne : p.2 ≠ id := by
          intro h
          apply hnot
          rw [h]
          exact List.mem_map_of_mem (f := Prod.snd) hm
        show (if p.2 = id then none else M.lookup id) = some l
        rw [if_neg hne]
        exact (hp id l).1 (List.mem_cons_of_mem _ hm)
      · intro h
        obtain ⟨hne, h⟩ := lease.lookup_delete_ne h
        rcases List.mem_cons.1 ((hp id l).2 h) with he | hm
        · exact absurd (congrArg Prod.snd he) hne
        · exact hm
    iintro ⟨Hl, H⟩
    icases (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) => iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} E x.2)) (x := p) (xs := rest)).1 $$ Hl with ⟨Hexp, Hl⟩
    icases (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x (E i)) hM).1 $$ H
      with ⟨Hp, H⟩
    ihave H := (ih (M.delete p.2) hnd' hp') $$ [$Hl $H]
    iapply (BigSepM.bigSepM_delete (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hM).2
    iframe H
    iapply (lease.leaseMeta_splitE (GF := GF) γl p.2 p.1).2
    iexists E p.2
    iframe Hexp Hp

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
