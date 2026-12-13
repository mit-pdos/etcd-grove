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

/-- **A `Remaining()` read, as a clock bound** (`Promote`'s second loop, #90 r17): the caller's bound `r`, or the read's
`mono` (at least `r`), and without the premise `leasesNoExpiry`, under S3, for a monotonic expiry, the reading in `(0,
2^62)` and the result exact (`remainingAt`, `startNano` the caller's `s0`). -/
theorem lease.remainingAt_clk (e : _root_.Perennial.time.Time) (r d s0 : w64) :
    globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗ machineClockLb r ∗ remainingAt (GF := GF) e r d ⊢
      ∃ m : w64, machineClockLb m ∗ ⌜sint.Z r ≤ sint.Z m⌝ ∗
        ⌜¬ leasesNoExpiry → xS3 → e.hasMono = true → (0 < sint.Z m ∧ sint.Z m < 2 ^ 62) ∧
          sint.Z d = max (sint.Z e.ext' + sint.Z s0 - sint.Z m) minI64⌝ := by
  iintro ⟨#Hs0, #Hr, #Hat⟩
  iunfold remainingAt at Hat
  icases Hat with (%Hne | ⟨%s, %mono, #Hs, #Hm, %h1, %h2, %h3, -⟩)
  · iexists r
    iframe Hr
    ipureintro
    exact ⟨Int.le_refl _, fun h => absurd Hne h⟩
  · icombine Hs Hs0 gives %Hss
    subst Hss
    iexists mono
    iframe Hm
    ipureintro
    exact ⟨h1, fun _ hS hm => ⟨h2 hS hm, h3 hS hm⟩⟩

/-- **What `Promote`'s sort gives back**, either arm (#90 r17): a bound `m` of the clock and, under the keyed premise,
the sort's end `T1 ∈ [T0, m]` with its output near-sorted by the keys within `T1 − T0`. -/
theorem lease.sortOut_promote (ls ls' : List (Loc × w64)) (s : w64) (E : w64 → _root_.Perennial.time.Time)
    (T0 : Int) :
    sortGapOut (lease.promoteSortG (GF := GF) ls s E T0) ls ls' ⊢
      |==> ∃ (T1 : Int) (m : w64), machineClockLb m ∗ ⌜lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧
        T1 ≤ sint.Z m ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls'⌝ := by
  by_cases hC : lease.promoteSortC ls s E T0
  · rw [lease.promoteSortG, if_pos hC]
    simp only [sortGapOut, lease.expiryGap, lease.clkAt]
    iintro ⟨-, %T1, ⟨%m, #Hm, %hm⟩, %h⟩
    imodintro
    iexists T1, m
    iframe Hm
    ipureintro
    intro _
    exact ⟨h.1, hm, h.2⟩
  · rw [lease.promoteSortG, if_neg hC]
    iintro -
    imod (machineClockLb_min (L := hG.goose_localGS)) with #Hm
    imodintro
    iexists T0, clockMinReading
    iframe Hm
    ipureintro
    intro h
    exact absurd h hC

/-- **A `Remaining()` of a sorted lease, under the keyed premise** (#90 r17): its reading `m` in `(0, 2^62)` and its
result exactly the lease's key less `m` (`inclass_rem`). -/
theorem lease.promote_rem_exact {ls : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 : Int} {a : Loc × w64} {m rem : w64} (hC : lease.promoteSortC ls s E T0) (ha : a ∈ ls)
    (h : ¬ leasesNoExpiry → xS3 → (E a.2).hasMono = true → (0 < sint.Z m ∧ sint.Z m < 2 ^ 62) ∧
      sint.Z rem = max (sint.Z (E a.2).ext' + sint.Z s - sint.Z m) minI64) :
    0 < sint.Z m ∧ sint.Z m < 2 ^ 62 ∧ sint.Z rem = lease.expiryKey s E a - sint.Z m := by
  obtain ⟨hne, hS, hall⟩ := hC
  obtain ⟨hm, hk0, -⟩ := hall a ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := h hne hS hm
  exact ⟨h1, h2, inclass_rem (K := lease.expiryKey s E a) hk0 h2 h3⟩

/-- A lent share, as the points-to. -/
theorem lease.expiryFrag_some (l : Loc) (q : DFrac) (e : _root_.Perennial.time.Time) :
    expiryFrag (GF := GF) l (some (q, e)) ⊣⊢ lsF go!"expiry" l ↦{q} e := .rfl

/-! ### `Promote`'s second loop, its pure invariant (#90 r18) -/

/-- The keyed premise's ranges, over the sort's output (`pileRange`), at an epoch start `1 ≤ sE ≤ T0`. -/
theorem lease.pileRange_of_sortC {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 sE : Int} (hC : lease.promoteSortC ls s E T0) (hp : ls'.Perm ls) (h1 : 1 ≤ sE) (h2 : sE ≤ T0) :
    pileRange (lease.expiryKey s E) ls' sE T0 :=
  ⟨h1, h2, fun x hx => ⟨(hC.2.2 x (hp.mem_iff.1 hx)).2.1, (hC.2.2 x (hp.mem_iff.1 hx)).2.2⟩⟩

/-- **The second loop's pure invariant** (`Promote`, `ls:573-593`; #90 r18), after `n` leases at the clock bound `τ`:
for every epoch start `1 ≤ sE ≤ T0`, under the keyed premise (`promoteSortC`, the sort's start `T0`) and an in-class
revoke rate `rr` (`xClass`'s), `pileInv` over the sorted leases' keys, the sort's end `T1`, the target `3·rr/4`'s word. -/
def lease.promoteLoopInv (ls ls' : List (Loc × w64)) (s : w64) (E : w64 → _root_.Perennial.time.Time)
    (T0 T1 : Int) (rr : w64) (n : Nat) (τ : Int) (bw nw ex : w64) : Prop :=
  ∀ sE : Int, 1 ≤ sE → sE ≤ T0 → lease.promoteSortC ls s E T0 → 2 ≤ sint.Z rr → sint.Z rr ≤ 1333333333 →
    pileInv (lease.expiryKey s E) ls' sE T1 (sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4))) n τ bw nw ex

/-- What `remainingAt_clk` gives of a lent expiry's `Remaining()` at the reading `m`. -/
abbrev lease.remFact (s : w64) (e : _root_.Perennial.time.Time) (m rem : w64) : Prop :=
  ¬ leasesNoExpiry → xS3 → e.hasMono = true → (0 < sint.Z m ∧ sint.Z m < 2 ^ 62) ∧
    sint.Z rem = max (sint.Z e.ext' + sint.Z s - sint.Z m) minI64

/-- **Before the loop** (`baseWindow := leases[0].Remaining()`, read at `τ0`, after the sort's end). -/
theorem lease.promoteLoop_init {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {a0 : Loc × w64} {mS τ0 rem0 : w64} (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ T1 ≤ sint.Z mS ∧
      sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (ha : ls'[0]? = some a0) (hτ : sint.Z mS ≤ sint.Z τ0) (hrem : lease.remFact s (E a0.2) τ0 rem0) :
    lease.promoteLoopInv ls ls' s E T0 T1 rr 0 (sint.Z τ0) rem0 (rem0 + W64 1000000000) (W64 0) := by
  intro sE h1 h2 hC _ _
  obtain ⟨hT01, hT1m, -⟩ := hT hC
  obtain ⟨-, -, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  exact pileInv_init ha (lease.pileRange_of_sortC hC hp h1 h2) hT01 (Int.le_trans hT1m hτ) hr

/-- **A new window** (`remaining > nextWindow`). -/
theorem lease.promoteLoop_newwin {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ : Int} {bw nw ex : w64} {a : Loc × w64} {m rem : w64}
    (hp : ls'.Perm ls) (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1)
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) :
    lease.promoteLoopInv ls ls' s E T0 T1 rr (n + 1) (sint.Z m) rem (rem + W64 1000000000) (W64 1) := by
  intro sE h1 h2 hC hr1 hr2
  obtain ⟨-, -, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  exact pileInv_newwin (hI sE h1 h2 hC hr1 hr2) ha (lease.pileRange_of_sortC hC hp h1 h2) (hT hC) hτ hr

/-- **A lease within the window's target** (`expires++`, `expires ≤ target`). -/
theorem lease.promoteLoop_count {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ τl : Int} {bw nw ex : w64}
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (hτ : τ ≤ τl) (hn : (n : Int) < 2 ^ 62) :
    lease.promoteLoopInv ls ls' s E T0 T1 rr (n + 1) τl bw nw (ex + W64 1) := by
  intro sE h1 h2 hC hr1 hr2
  exact (pileInv_count (hI sE h1 h2 hC hr1 hr2) (target_word hr1 hr2).1 hτ hn).2

/-- **A piled lease** (`expires++` past the target, `delay := promoteDelay(expires, target, remaining −
baseWindow)`, `nextWindow = baseWindow + delay`), the invariant at the piled refresh's reading `τr`. -/
theorem lease.promoteLoop_pile {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ τr : Int} {bw nw ex : w64} {a : Loc × w64} {m rem dl : w64}
    (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) (hn : (n : Int) < 2 ^ 62)
    (hwin : ¬ sint.Z nw < sint.Z rem)
    (hpile : ¬ sint.Z (ex + W64 1) ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
    (hdl : 0 ≤ sint.Z (ex + W64 1) → 1 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ∧
        sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ≤ 9223372036 →
      sint.Z dl = promoteDelayZ (sint.Z (ex + W64 1)) (sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
        (sint.Z (rem - bw)))
    (hτr : sint.Z m ≤ τr) :
    lease.promoteLoopInv ls ls' s E T0 T1 rr (n + 1) τr bw (bw + dl) (ex + W64 1) := by
  intro sE h1 h2 hC hr1 hr2
  obtain ⟨hT01, hnear⟩ := hT hC
  have hinv := hI sE h1 h2 hC hr1 hr2
  have htg := target_word hr1 hr2
  obtain ⟨-, hm62, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  have hx1 := (pileInv_count hinv htg.1 hτ hn).1
  have hex := hinv.2.2.1
  rw [hx1] at hpile hdl
  have hdl' := hdl (by omega) ⟨htg.1, by omega⟩
  obtain ⟨-, -, -, hI'⟩ := pileInv_pile hinv ha hnear (lease.pileRange_of_sortC hC hp h1 h2) hT01 hτ hm62 hn hr
    (by omega) htg.1 htg.2 (by omega) hdl'
  exact pileInv_later hτr hI'

/-- **A piled lease's `.promote` entry meets the floor** (#90 r18), under the keyed premise and an in-class rate: the
second loop's invariant at the epoch's start `sa` (`1 ≤ sa ≤ T0`), the piled step's hypotheses (`promoteLoop_pile`'s),
the refresh's reading `ra` at or after the lease's `Remaining()` reading `m` and within the drift bound of the start,
and the entry's value (`Lease.refresh.spec`'s S3 post, at `addDurationSat(delay, extend)`). -/
theorem lease.promoteLoop_floor_piled {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ : Int} {bw nw ex : w64} {a : Loc × w64} {m rem dl : w64}
    {sa ra : w64 × Nat} {ε : Nat} {D mx tx : Int}
    (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) (hn : (n : Int) < 2 ^ 62)
    (hwin : ¬ sint.Z nw < sint.Z rem)
    (hpile : ¬ sint.Z (ex + W64 1) ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
    (hdl : 0 ≤ sint.Z (ex + W64 1) → 1 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ∧
        sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ≤ 9223372036 →
      sint.Z dl = promoteDelayZ (sint.Z (ex + W64 1)) (sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
        (sint.Z (rem - bw)))
    (hs1 : 1 ≤ sint.Z sa.1) (hsT : sint.Z sa.1 ≤ T0) (hτr : sint.Z m ≤ sint.Z ra.1)
    (hpair : Clock.clockPairOk sa ra)
    (hmx : mx = sint.Z ra.1 + addDurationSatZ (addDurationSatZ (sint.Z dl) D) (ttlDurationZ tx))
    (hns : addDurationSatZ (addDurationSatZ (sint.Z dl) D) (ttlDurationZ tx) < maxI64)
    (hC : lease.promoteSortC ls s E T0) (hr1 : 2 ≤ sint.Z rr) (hr2 : sint.Z rr ≤ 1333333333) :
    floorOk (sa.2 : Rat) D (promoteEntry ε ra mx tx) := by
  obtain ⟨hT01, hnear⟩ := hT hC
  have hinv := hI _ hs1 hsT hC hr1 hr2
  have htg := target_word hr1 hr2
  obtain ⟨-, hm62, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  have hx1 := (pileInv_count hinv htg.1 hτ hn).1
  have hex := hinv.2.2.1
  obtain ⟨b, xb, τb, -, -, hT1b, hτb, -⟩ := hinv.1
  rw [hx1] at hpile hdl
  have hdl' := hdl (by omega) ⟨htg.1, by omega⟩
  obtain ⟨-, hdel, -, -⟩ := pileInv_pile hinv ha hnear (lease.pileRange_of_sortC hC hp hs1 hsT) hT01 hτ hm62 hn hr
    (by omega) htg.1 htg.2 (by omega) hdl'
  exact promote_floor_piled_at hpair (by omega) hmx hns (hdel _ hτr)


/-- (#90 r57) **A piled lease's delay reaches the epoch's start** (`pileInv_pile`'s delay fact, as in
`promoteLoop_floor_piled`): saturated, or the refresh's reading `ra` plus the delay is at least the start `sa`. -/
theorem lease.promoteLoop_delay_piled {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ : Int} {bw nw ex : w64} {a : Loc × w64} {m rem dl : w64}
    {sa ra : w64 × Nat}
    (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) (hn : (n : Int) < 2 ^ 62)
    (hwin : ¬ sint.Z nw < sint.Z rem)
    (hpile : ¬ sint.Z (ex + W64 1) ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
    (hdl : 0 ≤ sint.Z (ex + W64 1) → 1 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ∧
        sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ≤ 9223372036 →
      sint.Z dl = promoteDelayZ (sint.Z (ex + W64 1)) (sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
        (sint.Z (rem - bw)))
    (hs1 : 1 ≤ sint.Z sa.1) (hsT : sint.Z sa.1 ≤ T0) (hτr : sint.Z m ≤ sint.Z ra.1)
    (hC : lease.promoteSortC ls s E T0) (hr1 : 2 ≤ sint.Z rr) (hr2 : sint.Z rr ≤ 1333333333) :
    sint.Z dl = maxI64 ∨ sint.Z sa.1 ≤ sint.Z ra.1 + sint.Z dl := by
  obtain ⟨hT01, hnear⟩ := hT hC
  have hinv := hI _ hs1 hsT hC hr1 hr2
  have htg := target_word hr1 hr2
  obtain ⟨-, hm62, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  have hx1 := (pileInv_count hinv htg.1 hτ hn).1
  have hex := hinv.2.2.1
  obtain ⟨b, xb, τb, -, -, hT1b, hτb, -⟩ := hinv.1
  rw [hx1] at hpile hdl
  have hdl' := hdl (by omega) ⟨htg.1, by omega⟩
  obtain ⟨-, hdel, -, -⟩ := pileInv_pile hinv ha hnear (lease.pileRange_of_sortC hC hp hs1 hsT) hT01 hτ hm62 hn hr
    (by omega) htg.1 htg.2 (by omega) hdl'
  exact hdel _ hτr

/-- (#90 r41) **A piled lease's gap to the base, from below** (`promote_no_overflow_piled`'s `−g < 2^60`): under the
keyed premise and an in-class rate, at an epoch start `sE ∈ [1, T0]`, `g = remaining − baseWindow ≥ sE − m`
(`pile_gap`, through `inclass_gap`), `m` the lease's `Remaining()` reading. -/
theorem lease.promoteLoop_gap {ls ls' : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ : Int} {bw nw ex : w64} {a : Loc × w64} {m rem : w64} {sE : Int}
    (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) (hs1 : 1 ≤ sE) (hsT : sE ≤ T0)
    (hC : lease.promoteSortC ls s E T0) (hr1 : 2 ≤ sint.Z rr) (hr2 : sint.Z rr ≤ 1333333333) :
    sE - sint.Z m ≤ sint.Z (rem - bw) := by
  obtain ⟨hT01, hnear⟩ := hT hC
  have hinv := hI sE hs1 hsT hC hr1 hr2
  obtain ⟨-, hm62, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  obtain ⟨⟨b, xb, τb, hbn, hxb, hT1b, hτb, hbw⟩, -, -, -⟩ := hinv
  obtain ⟨-, -, hK⟩ := lease.pileRange_of_sortC hC hp hs1 hsT
  have hKl := hK a (List.mem_of_getElem? ha)
  have hKb := hK xb (List.mem_of_getElem? hxb)
  have hnear' : lease.expiryKey s E xb ≤ lease.expiryKey s E a + (T1 - T0) := by
    rcases Nat.lt_or_eq_of_le hbn with hlt | heq
    · exact hnear b n xb a hlt trivial hxb ha
    · subst heq; rw [hxb] at ha; cases ha; omega
  have hbr : -(2 ^ 62) < sint.Z bw ∧ sint.Z bw ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
    rw [hbw]; simp only [pileB] at hKb; omega
  have hlr : -(2 ^ 62) < sint.Z rem ∧ sint.Z rem ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
    rw [hr]; simp only [pileB] at hKl; omega
  have hg := inclass_gap (s := sE) (T0 := T0) (T1 := T1) hbw hr hnear' hT1b hsT hbr hlr
  rw [hg.2]
  exact hg.1

/-! ### (#90 r27) The piled expiry is at least the first loop's (`hv0`'s second half) -/

/-- (#90 r27) **The second loop's delay floor at the sort's start**: `promoteLoopInv` holds at every epoch start
`1 ≤ sE ≤ T0`, so at `sE := T0` itself (the clock bound after every first-loop reading): a piled lease's delay is
saturated or reaches `T0` from its refresh reading `t ≥ τ_l`. With a first-loop reading `a1 ≤ T0`, the delay reaches
`a1`. -/
theorem lease.pile_delay_first {T0 a1 t dl : Int} (ha1 : a1 ≤ T0) (h : dl = maxI64 ∨ T0 ≤ t + dl) :
    dl = maxI64 ∨ a1 ≤ t + dl := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (by omega)

/-- (#90 r27) **A piled refresh does not move an expiry earlier** (pure): the first loop's refresh at the reading `a1`
(`refresh(extend)`: `a1 + addDurationSat(D, TT)`, not saturated) and the pile-up's at the reading `t`
(`refresh(addDurationSat(delay, D))`: `t + addDurationSat(addDurationSat(delay, D), TT)`, not saturated), the delay
saturated or reaching `a1` from `t`: the second expiry is at least the first. `D ≥ 0` (the extension) and `TT` a
duration (`ttlDuration`, in the `int64` range). -/
theorem lease.piled_ge_first {a1 t delay D TT : Int} (hD0 : 0 ≤ D) (hTT : minI64 ≤ TT)
    (hns1 : addDurationSatZ D TT < maxI64)
    (hns : addDurationSatZ (addDurationSatZ delay D) TT < maxI64)
    (hd : delay = maxI64 ∨ a1 ≤ t + delay) :
    a1 + addDurationSatZ D TT ≤ t + addDurationSatZ (addDurationSatZ delay D) TT := by
  have h := promote_sat_ge (s := a1) (t := t) (D := D) (TT := TT) hns hd
  have h1 := addDurationSatZ_cases D TT
  generalize addDurationSatZ (addDurationSatZ delay D) TT = y at h hns ⊢
  generalize addDurationSatZ D TT = z at h1 hns1 ⊢
  simp only [maxI64, minI64] at *
  omega

theorem lease.ttlDurationZ_ge (t : Int) : minI64 ≤ ttlDurationZ t := by
  unfold ttlDurationZ clampI64; omega

/-- (#90 r27) **`hv0`'s second half, in `Promote`'s second loop** (`lessorTimeMuQ_repromote`'s `v0.2 + s ≤ x.m` under
the class): a piled lease (`promoteLoop_pile`'s hypotheses) refreshed at `ra` after its `Remaining()` reading `m`,
whose first-loop refresh read `a1 ≤ T0` (the sort began after the first loop) and gave the unsaturated expiry `m1 = a1 +
addDurationSat(D, ttl)`, gets the unsaturated expiry `mx ≥ m1`. The second loop's invariant is taken at the epoch start
`T0` (`promoteLoopInv` holds at every start in `[1, T0]`): its delay floor `T0 ≤ ra + delay` (`pileInv_pile`) is
what the piled refresh's growth over the first needs, as the epoch start's `ms ≤ T0` is what the floor needs. -/
theorem lease.promoteLoop_piled_ge_first {ls ls' : List (Loc × w64)} {s : w64}
    {E : w64 → _root_.Perennial.time.Time}
    {T0 T1 : Int} {rr : w64} {n : Nat} {τ : Int} {bw nw ex : w64} {a : Loc × w64} {m rem dl : w64}
    {ra : w64 × Nat} {D a1 m1 mx tx : Int}
    (hp : ls'.Perm ls)
    (hT : lease.promoteSortC ls s E T0 → T0 ≤ T1 ∧ sortGap.nearSorted (lease.expiryKey s E) (T1 - T0) ls')
    (hI : lease.promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex) (ha : ls'[n]? = some a) (hτ : τ ≤ sint.Z m)
    (hrem : lease.remFact s (E a.2) m rem) (hn : (n : Int) < 2 ^ 62)
    (hwin : ¬ sint.Z nw < sint.Z rem)
    (hpile : ¬ sint.Z (ex + W64 1) ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
    (hdl : 0 ≤ sint.Z (ex + W64 1) → 1 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ∧
        sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ≤ 9223372036 →
      sint.Z dl = promoteDelayZ (sint.Z (ex + W64 1)) (sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)))
        (sint.Z (rem - bw)))
    (hT0 : 1 ≤ T0) (ha1 : a1 ≤ T0) (hτr : sint.Z m ≤ sint.Z ra.1) (hD0 : 0 ≤ D)
    (hm1 : m1 = a1 + addDurationSatZ D (ttlDurationZ tx)) (hns1 : addDurationSatZ D (ttlDurationZ tx) < maxI64)
    (hmx : mx = sint.Z ra.1 + addDurationSatZ (addDurationSatZ (sint.Z dl) D) (ttlDurationZ tx))
    (hns : addDurationSatZ (addDurationSatZ (sint.Z dl) D) (ttlDurationZ tx) < maxI64)
    (hC : lease.promoteSortC ls s E T0) (hr1 : 2 ≤ sint.Z rr) (hr2 : sint.Z rr ≤ 1333333333) :
    m1 ≤ mx := by
  obtain ⟨hT01, hnear⟩ := hT hC
  have hinv := hI T0 hT0 (Int.le_refl _) hC hr1 hr2
  have htg := target_word hr1 hr2
  obtain ⟨-, hm62, hr⟩ := lease.promote_rem_exact hC (hp.mem_iff.1 (List.mem_of_getElem? ha)) hrem
  have hx1 := (pileInv_count hinv htg.1 hτ hn).1
  have hex := hinv.2.2.1
  rw [hx1] at hpile hdl
  have hdl' := hdl (by omega) ⟨htg.1, by omega⟩
  obtain ⟨-, hdel, -, -⟩ := pileInv_pile hinv ha hnear (lease.pileRange_of_sortC hC hp hT0 (Int.le_refl _)) hT01
    hτ hm62 hn hr (by omega) htg.1 htg.2 (by omega) hdl'
  rw [hm1, hmx]
  exact lease.piled_ge_first hD0 (lease.ttlDurationZ_ge tx) hns1 hns
    (lease.pile_delay_first ha1 (hdel _ hτr))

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
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c (ltRevAnc γl id)) ∗
    lsF go!"remainingTTL" l ↦{DFrac.own 1} (W64 0) ∗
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

/-! ### `Promote`'s second loop: the halves of the leases not yet visited stay lent (#90 r17) -/

/-- **A lease's state under the lock during `Promote`'s second loop**, after `n` leases of the sorted list `ls`: a
lease still to come (its id in `ls.drop n`) has its `leaseMetaE` at the sort's value `E id` (its half of `expiry` is
in the loop's list); a lease visited is back to `leaseMeta`. -/
def lease.pendMeta (γl : GName) (ls : List (Loc × w64)) (E : w64 → _root_.Perennial.time.Time) (n : Nat) (id : w64)
    (l : Loc) : IProp GF :=
  if id ∈ (ls.drop n).map Prod.snd then lease.leaseMetaE γl id l (E id) else leaseMeta γl id l 1

/-- Before the loop: every lease is still to come. -/
theorem lease.pend_init (γl : GName) (ls : List (Loc × w64)) (E : w64 → _root_.Perennial.time.Time)
    (M : GMap w64 Loc) (h : ∀ (id : w64) (l : Loc), M.lookup id = some l → id ∈ ls.map Prod.snd) :
    ([∗map] id ↦ l ∈ M, lease.leaseMetaE (GF := GF) γl id l (E id)) ⊢
      [∗map] id ↦ l ∈ M, lease.pendMeta γl ls E 0 id l :=
  BigSepM.bigSepM_mono (PROP := IProp GF) (fun {k x} hk => by
    rw [show lease.pendMeta (GF := GF) γl ls E 0 k x = lease.leaseMetaE γl k x (E k) from by
      unfold lease.pendMeta; rw [List.drop_zero, if_pos (h k x hk)]])

/-- After the loop: every lease is back to `leaseMeta`. -/
theorem lease.pend_done (γl : GName) (ls : List (Loc × w64)) (E : w64 → _root_.Perennial.time.Time)
    (M : GMap w64 Loc) (n : Nat) (hn : ls.length ≤ n) :
    ([∗map] id ↦ l ∈ M, lease.pendMeta (GF := GF) γl ls E n id l) ⊢
      [∗map] id ↦ l ∈ M, leaseMeta γl id l 1 :=
  BigSepM.bigSepM_mono (PROP := IProp GF) (fun {k x} _ => by
    rw [show lease.pendMeta (GF := GF) γl ls E n k x = leaseMeta γl k x 1 from by
      unfold lease.pendMeta; rw [List.drop_eq_nil_of_le hn, if_neg (by simp)]])

/-- **The next lease** (`ls[n] = a`): its half of `expiry` and its `leaseMetaE`, at `E a.2`, taken from the list and the
map; given back as `leaseMeta` (at any expiry), the map is the next step's. -/
theorem lease.pend_take (γl : GName) (ls : List (Loc × w64)) (E : w64 → _root_.Perennial.time.Time)
    (M : GMap w64 Loc) (n : Nat) (a : Loc × w64) (ha : ls[n]? = some a) (hnd : (ls.map Prod.snd).Nodup)
    (hM : M.lookup a.2 = some a.1) :
    ([∗list] p ∈ ls.drop n, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
      ([∗map] id ↦ l ∈ M, lease.pendMeta (GF := GF) γl ls E n id l) ⊢
      lsF go!"expiry" a.1 ↦{DFrac.own (1 : Qp).half} E a.2 ∗ lease.leaseMetaE γl a.2 a.1 (E a.2) ∗
        ([∗list] p ∈ ls.drop (n + 1), lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
        (leaseMeta γl a.2 a.1 1 -∗ [∗map] id ↦ l ∈ M, lease.pendMeta γl ls E (n + 1) id l) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 ha
  have hdrop : ls.drop n = a :: ls.drop (n + 1) := by rw [List.drop_eq_getElem_cons hlt, hget]
  have hnd' : ((ls.drop n).map Prod.snd).Nodup := by
    rw [List.map_drop]; exact List.Nodup.sublist (List.drop_sublist _ _) hnd
  rw [hdrop, List.map_cons, List.nodup_cons] at hnd'
  obtain ⟨hnot, -⟩ := hnd'
  have hin : a.2 ∈ (ls.drop n).map Prod.snd := by rw [hdrop, List.map_cons]; exact List.mem_cons_self
  iintro ⟨Hl, Hm⟩
  rw [hdrop]
  icases (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) => iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} E x.2)) (x := a) (xs := ls.drop (n + 1))).1 $$ Hl with ⟨Ha, Hl⟩
  icases (BigSepM.bigSepM_delete (Φ := fun i x => lease.pendMeta (GF := GF) γl ls E n i x) hM).1 $$ Hm
    with ⟨Hp, Hm⟩
  ihave Hp : lease.leaseMetaE (GF := GF) γl a.2 a.1 (E a.2) $$ [Hp]
  · rw [show lease.pendMeta (GF := GF) γl ls E n a.2 a.1 = lease.leaseMetaE γl a.2 a.1 (E a.2) from by
      unfold lease.pendMeta; rw [if_pos hin]]
    iexact Hp
  iframe Ha Hp Hl
  iintro Hmeta
  iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.pendMeta (GF := GF) γl ls E (n + 1) i x) hM).2
  isplitl [Hmeta]
  · rw [show lease.pendMeta (GF := GF) γl ls E (n + 1) a.2 a.1 = leaseMeta γl a.2 a.1 1 from by
      unfold lease.pendMeta; rw [if_neg hnot]]
    iexact Hmeta
  iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => lease.pendMeta (GF := GF) γl ls E n i x)
    (Ψ := fun i x => lease.pendMeta (GF := GF) γl ls E (n + 1) i x) (fun {k x} hk => by
      have hne := (lease.lookup_delete_ne hk).1
      have hiff : k ∈ (ls.drop n).map Prod.snd ↔ k ∈ (ls.drop (n + 1)).map Prod.snd := by
        rw [hdrop, List.map_cons, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact absurd h hne
          · exact h
        · exact Or.inr
      rw [show lease.pendMeta (GF := GF) γl ls E n k x = lease.pendMeta γl ls E (n + 1) k x from by
        unfold lease.pendMeta; simp only [hiff]]))
  iexact Hm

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

/-! ### The bridge: an in-class first loop meets the keyed sort's premises (#90 r19, r16 (d) (4)) -/

/-- **A lease's `leaseMeta` at its TTL `t` and remaining TTL `r`, its expiry with a fact `P`** (#90 r19: `Promote`'s
first loop, which records of each refreshed lease what the refresh's posts say of its expiry). -/
def lease.leaseMetaF (γl : GName) (id : w64) (l : Loc) (r t : w64) (P : _root_.Perennial.time.Time → Prop) :
    IProp GF :=
  iprop(lsF go!"ID" l ↦□ id ∗ lsF go!"ttl" l ↦□ t ∗
    (∃ c : GoChan, lsF go!"revokec" l ↦□ c ∗ revokeRecv c (ltRevAnc γl id)) ∗
    lsF go!"remainingTTL" l ↦{DFrac.own 1} r ∗
    (∃ (e : _root_.Perennial.time.Time) (oa : Option Clock.ClockAnchor),
      lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗ leaseAnchor oa ∗ xexpFrag γl id 1 (xv e) ∗ ⌜P e⌝) ∗
    sync.isRWMutexGuard (lsF go!"expiryMu" l) (leaseExpiry l))

/-- **What `Promote`'s first-loop refresh says of a lease's expiry `e`** (its start `s`, the extension `D`, the
lease's remaining TTL `r` and TTL `t`, the loop's clock bound `m`): under S3 and the class (`D` and the added TTL in
range, `xClass`'s per-lease part), `e` has a monotonic reading and its key `ext' + s` is in `(0, m + pileB]`;
(#90 r42) and it is the refresh's reading `a1 ≤ m` plus the unsaturated sum (what a piled refresh's growth over it
needs, `promoteLoop_piled_ge_first`). -/
def lease.firstFact (s : w64) (D : Int) (r t : w64) (m : Int) (e : _root_.Perennial.time.Time) : Prop :=
  xS3 → 0 ≤ D → D ≤ promoteDMax → 0 ≤ addedTTL (sint.Z r) (sint.Z t) →
    addedTTL (sint.Z r) (sint.Z t) ≤ maxLeaseTTLZ →
    e.hasMono = true ∧ 0 < sint.Z e.ext' + sint.Z s ∧ sint.Z e.ext' + sint.Z s ≤ m + pileB ∧
    ∃ a1 : Int, a1 ≤ m ∧
      sint.Z e.ext' + sint.Z s = a1 + addDurationSatZ D (ttlDurationZ (addedTTL (sint.Z r) (sint.Z t))) ∧
      addDurationSatZ D (ttlDurationZ (addedTTL (sint.Z r) (sint.Z t))) < maxI64

theorem lease.firstFact_le {s : w64} {D : Int} {r t : w64} {m m' : Int} {e : _root_.Perennial.time.Time}
    (h : lease.firstFact s D r t m e) (hm : m ≤ m') : lease.firstFact s D r t m' e := by
  intro hS h1 h2 h3 h4
  obtain ⟨a, b, c, a1, ha1, hs, hn⟩ := h hS h1 h2 h3 h4
  exact ⟨a, b, by omega, a1, by omega, hs, hn⟩

/-- **The refresh's posts give the fact** (at the refresh's reading `a`, `startNano` `s`): the class's `hasMono`, the
monotonic equation of the sum, the reading's positivity under S3 (`leaseAnchor_mono_lt`). -/
theorem lease.firstFact_refresh {s : w64} {D : Int} {r t : w64} {m : w64} {e : _root_.Perennial.time.Time}
    {a : Clock.ClockAnchor} (hs : a.s = s) (hm : sint.Z a.mono ≤ sint.Z m)
    (hpos : xS3 → 0 < sint.Z a.mono)
    (hin : xS3 → 0 ≤ D → D ≤ promoteDMax → 0 ≤ sint.Z (if 0 < sint.Z r then r else t) →
      sint.Z (if 0 < sint.Z r then r else t) ≤ 946080000 → e.hasMono = true)
    (hsum : xS3 → e.hasMono = true →
      sint.Z e.ext' + sint.Z a.s =
        sint.Z a.mono + addDurationSatZ D (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) ∧
      addDurationSatZ D (ttlDurationZ (sint.Z (if 0 < sint.Z r then r else t))) < maxI64) :
    lease.firstFact s D r t (sint.Z m) e := by
  intro hS hD0 hD1 ht0 ht1
  rw [← addedTTL_sint] at ht0 ht1
  have hmono := hin hS hD0 hD1 ht0 (by simpa [maxLeaseTTLZ] using ht1)
  obtain ⟨hk, hns⟩ := hsum hS hmono
  rw [hs] at hk
  obtain ⟨-, hk1, hk2⟩ := inclass_key (hpos hS) hm hD0 hD1 ht0 ht1 hk
  exact ⟨hmono, by omega, by omega, sint.Z a.mono, hm, by rw [← addedTTL_sint]; exact hk,
    by rw [← addedTTL_sint]; exact hns⟩

/-- `leaseMeta` at its words (its remaining TTL `0`, #90 r35 H4), with no fact. -/
theorem lease.leaseMeta_toF (γl : GName) (id : w64) (l : Loc) :
    leaseMeta (GF := GF) γl id l 1 ⊢ ∃ t : w64, lease.leaseMetaF γl id l (W64 0) t (fun _ => True) := by
  unfold leaseMeta lease.leaseMetaF
  iintro ⟨#H1, ⟨%t, #Ht⟩, #H3, Hr, ⟨%e, %oa, He, #Ha, Hx⟩, #H6⟩
  iexists t
  iframe H1 Ht H3 Hr H6
  iexists e, oa
  iframe He Ha Hx

/-- `leaseMetaF` forgets its words and fact (at the remaining TTL `0`, #90 r35 H4). -/
theorem lease.leaseMetaF_drop (γl : GName) (id : w64) (l : Loc) (r t : w64)
    (P : _root_.Perennial.time.Time → Prop) (hr : r = W64 0) :
    lease.leaseMetaF (GF := GF) γl id l r t P ⊢ leaseMeta γl id l 1 := by
  subst hr
  unfold leaseMeta lease.leaseMetaF
  iintro ⟨#H1, #Ht, #H3, Hr, ⟨%e, %oa, He, #Ha, Hx, -⟩, #H6⟩
  iframe H1 H3 H6
  isplitr
  · iexists t; iexact Ht
  isplitl [Hr]
  · iexact Hr
  iexists e, oa
  iframe He Ha Hx

theorem lease.leaseMetaF_mono (γl : GName) (id : w64) (l : Loc) (r t : w64)
    {P Q : _root_.Perennial.time.Time → Prop} (h : ∀ e, P e → Q e) :
    lease.leaseMetaF (GF := GF) γl id l r t P ⊢ lease.leaseMetaF γl id l r t Q := by
  unfold lease.leaseMetaF
  iintro ⟨#H1, #Ht, #H3, Hr, ⟨%e, %oa, He, #Ha, Hx, %Hp⟩, #H6⟩
  iframe H1 Ht H3 Hr H6
  iexists e, oa
  iframe He Ha Hx
  ipureintro; exact h e Hp

/-- `leaseMetaF` is the lessor's half of `expiry` at some `e` meeting `P`, and `leaseMetaE` at `e`. -/
theorem lease.leaseMetaF_E (γl : GName) (id : w64) (l : Loc) (r t : w64) (P : _root_.Perennial.time.Time → Prop)
    (hr : r = W64 0) :
    lease.leaseMetaF (GF := GF) γl id l r t P ⊢
      ∃ e, ⌜P e⌝ ∗ lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE γl id l e := by
  subst hr
  unfold lease.leaseMetaF lease.leaseMetaE
  iintro ⟨#H1, #Ht, #H3, Hr, ⟨%e, %oa, He, #Ha, Hx, %Hp⟩, #H6⟩
  iexists e
  iframe He H1 H3 H6
  isplitr
  · ipureintro; exact Hp
  isplitr
  · iexists t; iexact Ht
  isplitl [Hr]
  · iexact Hr
  iexists oa
  iframe Ha Hx

/-- **A choice over a map**: one witness per key, as a function. -/
theorem lease.bigSepM_choose {A : Type} (a0 : A) (Φ : w64 → Loc → A → IProp GF) : ∀ (M : GMap w64 Loc),
    ([∗map] id ↦ l ∈ M, ∃ a, Φ id l a) ⊢ ∃ f : w64 → A, [∗map] id ↦ l ∈ M, Φ id l (f id) := by
  intro M
  induction M using GMap.map_ind with
  | h0 =>
    iintro -
    iexists (fun _ => a0)
    iapply BigSepM.bigSepM_empty.2; itrivial
  | hins k v m hk ih =>
    iintro H
    icases (BigSepM.bigSepM_insert (Φ := fun i x => iprop(∃ a, Φ i x a)) hk).1 $$ H with ⟨⟨%a, Hv⟩, H⟩
    icases ih $$ H with ⟨%f, H⟩
    iexists (fun i => if i = k then a else f i)
    iapply (BigSepM.bigSepM_insert (Φ := fun i x => Φ i x ((fun i => if i = k then a else f i) i)) hk).2
    isplitl [Hv]
    · dsimp only; rw [if_pos rfl]; iexact Hv
    iapply (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => Φ i x (f i))
      (Ψ := fun i x => Φ i x ((fun i => if i = k then a else f i) i)) (fun {i x} hi => by
        have hne : i ≠ k := by
          intro e; subst e
          have hi' : m.lookup i = some x := hi
          rw [hk] at hi'; cases hi'
        dsimp only; rw [if_neg hne]))
    iexact H

/-- **`Promote`'s first loop's start**: the leases' remaining TTLs (all `0`, #90 r35 H4) and TTLs as functions of
the id. -/
theorem lease.leaseMetaF_init (γl : GName) (M : GMap w64 Loc) :
    ([∗map] id ↦ l ∈ M, leaseMeta (GF := GF) γl id l 1) ⊢
      ∃ Rm T : w64 → w64, ⌜∀ id, Rm id = W64 0⌝ ∗
        [∗map] id ↦ l ∈ M, lease.leaseMetaF γl id l (Rm id) (T id) (fun _ => True) := by
  iintro H
  ihave H := (BigSepM.bigSepM_mono (PROP := IProp GF) (Φ := fun i x => leaseMeta (GF := GF) γl i x 1)
    (Ψ := fun i x => iprop(∃ t : w64, lease.leaseMetaF (GF := GF) γl i x (W64 0) t (fun _ => True)))
    (fun {i x} _ => lease.leaseMeta_toF γl i x)) $$ H
  icases (lease.bigSepM_choose (W64 0)
    (fun i x (t : w64) => lease.leaseMetaF (GF := GF) γl i x (W64 0) t (fun _ => True)) M) $$ H
    with ⟨%f, H⟩
  iexists (fun _ => W64 0), f
  isplitr
  · ipureintro; intro _; rfl
  iexact H

/-- **The halves lent, with the facts** (`leaseMeta_lendE` from `leaseMetaF`s): each lent value meets its lease's
fact. -/
theorem lease.leaseMeta_lendP (γl : GName) (P : w64 → _root_.Perennial.time.Time → Prop) (ls : List (Loc × w64)) :
    ∀ (M : GMap w64 Loc),
    (ls.map Prod.snd).Nodup → (∀ (id : w64) (l : Loc), (l, id) ∈ ls ↔ M.lookup id = some l) →
    ([∗map] id ↦ l ∈ M, ∃ e, ⌜P id e⌝ ∗ lsF go!"expiry" l ↦{DFrac.own (1 : Qp).half} e ∗
      lease.leaseMetaE (GF := GF) γl id l e) ⊢
      ∃ E : w64 → _root_.Perennial.time.Time,
        ([∗list] p ∈ ls, lsF go!"expiry" p.1 ↦{DFrac.own (1 : Qp).half} E p.2) ∗
        ([∗map] id ↦ l ∈ M, lease.leaseMetaE γl id l (E id)) ∗ ⌜∀ p ∈ ls, P p.2 (E p.2)⌝ := by
  induction ls with
  | nil =>
    intro M _ hp
    iintro H
    iexists (fun _ => (⟨W64 0, W64 0, null⟩ : _root_.Perennial.time.Time))
    isplitr
    · iapply (BigSepL.bigSepL_nil_intro (P := (iprop(True) : IProp GF))); itrivial
    isplitl [H]
    · iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => iprop(∃ e, ⌜P i e⌝ ∗ lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗
          lease.leaseMetaE (GF := GF) γl i x e))
        (Ψ := fun i x => lease.leaseMetaE (GF := GF) γl i x ((fun _ => (⟨W64 0, W64 0, null⟩ :
          _root_.Perennial.time.Time)) i))
        (fun {k x} hk => absurd ((hp k x).2 hk) (by simp)))
      iexact H
    ipureintro; intro p hp; simp at hp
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
    icases (BigSepM.bigSepM_delete (Φ := fun i x => iprop(∃ e, ⌜P i e⌝ ∗
      lsF go!"expiry" x ↦{DFrac.own (1 : Qp).half} e ∗ lease.leaseMetaE (GF := GF) γl i x e)) hM).1 $$ H
      with ⟨⟨%e, %Hpe, Hexp, Hpm⟩, H⟩
    icases (ih (M.delete p.2) hnd' hp') $$ H with ⟨%E, Hl, Hm, %HE⟩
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
      iapply (BigSepL.bigSepL_cons (Φ := fun _ (x : Loc × w64) =>
        iprop(lsF go!"expiry" x.1 ↦{DFrac.own (1 : Qp).half} (if x.2 = p.2 then e else E x.2)))
        (x := p) (xs := rest)).2
      isplitl [Hexp]
      · iexact Hexp
      iexact Hl
    isplitl [Hpm Hm]
    · iapply (BigSepM.bigSepM_delete (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x
        (if i = p.2 then e else E i)) hM).2
      isplitl [Hpm]
      · rw [if_pos rfl]; iexact Hpm
      iapply (BigSepM.bigSepM_mono (PROP := IProp GF)
        (Φ := fun i x => lease.leaseMetaE (GF := GF) γl i x (E i))
        (Ψ := fun i x => lease.leaseMetaE (GF := GF) γl i x (if i = p.2 then e else E i))
        (fun {k x} hk => by rw [if_neg (lease.lookup_delete_ne hk).1]))
      iexact Hm
    ipureintro
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · simp only [if_pos rfl]; exact Hpe
    · rw [hE' q hq]; exact HE q hq

/-- **The bridge** (#90 r16 (d) (4)): after `Promote`'s first loop, with every lent expiry meeting its lease's first
fact at the sort's start `T0`, S3, `leasesNoExpiry` false, and the class (the extension and every lease's added TTL in
range), the keyed sort's premises hold. -/
theorem lease.promote_bridge {ls : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 D : Int} {Rm T : w64 → w64} (hF : ∀ p ∈ ls, lease.firstFact s D (Rm p.2) (T p.2) T0 (E p.2))
    (hne : ¬ leasesNoExpiry) (hS : xS3) (hD0 : 0 ≤ D) (hD1 : D ≤ promoteDMax)
    (hC : ∀ p ∈ ls, 0 ≤ addedTTL (sint.Z (Rm p.2)) (sint.Z (T p.2)) ∧
      addedTTL (sint.Z (Rm p.2)) (sint.Z (T p.2)) ≤ maxLeaseTTLZ) :
    lease.promoteSortC ls s E T0 :=
  ⟨hne, hS, fun p hp => let h := hF p hp hS hD0 hD1 (hC p hp).1 (hC p hp).2; ⟨h.1, h.2.1, h.2.2.1⟩⟩

/-- **The bridge from `xClass`** (the class over the leases' TTLs and remaining TTLs as maps). -/
theorem lease.promote_bridge_class {ls : List (Loc × w64)} {s : w64} {E : w64 → _root_.Perennial.time.Time}
    {T0 D mt rr : Int} {Rm T : w64 → w64} (hF : ∀ p ∈ ls, lease.firstFact s D (Rm p.2) (T p.2) T0 (E p.2))
    (hne : ¬ leasesNoExpiry) (hS : xS3)
    (hC : xClass mt rr D (fun id => some (sint.Z (T id))) (fun id => some (sint.Z (Rm id)))) :
    lease.promoteSortC ls s E T0 :=
  lease.promote_bridge hF hne hS hC.2.2.1.1 hC.2.2.1.2 (fun p _ => hC.2.2.2 p.2 _ _ rfl rfl)

end lemmas

end EtcdGrove
end Perennial
