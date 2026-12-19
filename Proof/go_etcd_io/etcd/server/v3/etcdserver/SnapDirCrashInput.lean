/- Crash evidence for a snapshot directory, including names owned by defrag. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CrashTakeNamed
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp
public import GooseLang.Ext.Fs.PathAgree

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.snapCrash
open Iris Iris.BI Iris.ProofMode Fs backend

section roots
set_option linter.unusedSectionVars false
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF]

/-- **The shared invariants of one generation have the crash's roots** (with its restart resources):
two of them agree on their roots. What `old_dir`'s callers need to use `snapDirKeptF` at the law's roots (D-T7-1; T7's, moved here
2026-11-25). -/
theorem crashRest_roots (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V' : Hist) (R R0 : Roots) (E : CoPset) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (L := L) R -∗ osSharedInv (L := L) R0 -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' ={E}=∗
      ⌜R0 = R⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V' := by
  iintro #Hsi #Hsi0 Hr
  unfold crashRest
  icases Hr with ⟨%Γb, %Γm, %F, %st, %st', %Γf, %Γt, %hrel, Hab, Ham, Hfs, HAt, Htok, Htl, Hcc⟩
  unfold crashShared
  icases Hcc with ⟨Has, %hsh, Hcm⟩
  unfold osSharedInv
  imod inv_acc hE $$ Hsi with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs, %Γn, Hs, HAn, %hcoh, Halen, HAlog⟩
  icases gAuth_lookup _ _ _ _ _ _ $$ Has Hs with %hVs
  simp only [histMap, GMap.lookup_singleton_eq, Option.some.injEq, Prod.mk.injEq] at hVs
  obtain ⟨hR, rfl⟩ := hVs
  imod Hclose $$ [Hs HAn Halen HAlog] with -
  · inext; iexists _, Γn; iframe; ipureintro; exact hcoh
  imod inv_acc hE $$ Hsi0 with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with ⟨%Vs0, %Γn0, Hs0, HAn0, %hcoh0, Halen0, HAlog0⟩
  icases gAuth_lookup _ _ _ _ _ _ $$ Has Hs0 with %hVs0
  simp only [histMap, GMap.lookup_singleton_eq, Option.some.injEq, Prod.mk.injEq] at hVs0
  obtain ⟨hR0, rfl⟩ := hVs0
  imod Hclose $$ [Hs0 HAn0 Halen0 HAlog0] with -
  · inext; iexists _, Γn0; iframe; ipureintro; exact hcoh0
  imodintro
  isplitr
  · ipureintro; rw [← hR0, hR]
  iexists Γb, Γm, F, st, st', Γf, Γt
  iframe Hab Ham Hfs HAt Htok Htl Has Hcm
  isplitr
  · ipureintro; exact hrel
  ipureintro; exact hsh

end roots

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt]

/-- Facts about the crashed tree, independent of how many old claims
cover it. A regular file left by an interrupted copy is allowed. -/
def namesSafeAt (V : Hist) (J : Ino) (N : NameSet) : Prop :=
  ∀ b, N.Mem b →
    (b ≠ go!".touch" → ∀ i : Ino, V.now.entry J b ≠ some (.dir i)) ∧
    (V.now.entry J b ≠ none → b.length ≤ 255)

/-- A read of the member's temporary names at this filesystem cut.
The caller receives the same crash resources, with no file consumed. -/
def tmpRead (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V : Hist) (R : Roots) (J : Ino) (E : CoPset) : IProp GF :=
  iprop(osSharedInv (L := L) R -∗
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ={E}=∗
    crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ∗
      ⌜namesSafeAt V J (.only defragTmpList)⌝)

/-- One path observation suffices, even in the caller with a one-shot
directory preservation proof. -/
def readPath (L : GooseLocalGS GF) (R : Roots) (V : Hist) (sd : GoString) (E : CoPset) : IProp GF :=
  iprop(∀ (dq : DFrac) (j : Ino), osPathS (L := L) R sd dq j ={E}=∗
    ⌜lookupH R V sd = some (.dir j)⌝ ∗ osPathS (L := L) R sd dq j)

/-- The filesystem fields of the old directory claim. The list xs
is fixed by the arm, before reading its matching history. -/
def dirFields (L : GooseLocalGS GF) (xs : List GoString) (sd : GoString) (J : Ino) (h : NamesH) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, L⟩
  iprop(∃ (d : GoString) (R : Roots) (q qc : Qp) (n : Nat),
    ⌜snap.snapDBPath sd = snap.snapDBPath d⌝ ∗ osInv ∗ osSharedInv R ∗ osPathS R d (DFrac.own q) J ∗
    osCallPerm (callKey R d) qc ∗ osNames J (.except xs) (DFrac.own 1) h ∗ osCommitLb n ∗
    ⌜∀ b, (NameSet.except xs).Mem b → b ≠ go!".touch" →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → ∀ j : Ino, h.valAfter J K b ≠ some (.dir j)⌝ ∗
    ⌜∀ b, (NameSet.except xs).Mem b →
      ∀ K : Nat → Prop, (∀ xe ∈ h.ents, xe.1 < n → K xe.1) → h.valAfter J K b ≠ none → b.length ≤ 255⌝)

variable [go.BasicIntoValInj]

/-- Read the old claim and put it back. The pinned prefix covers all
names. After cleanup the member supplies the temporary part at the same
cut, with its own commit bound. -/
theorem dirFields_crash (Q : OsState → OsState → Prop) (L L' : GooseLocalGS GF) (D : List Ino)
    (tt : Bool) (V : Hist) (R : Roots) (J J0 : Ino) (sd : GoString) (h : NamesH)
    (hJ : lookupH R V sd = some (.dir J)) (E : CoPset) (hE : ↑osShN ⊆ E) (xs : List GoString) :
    ⊢ readPath L R V sd E -∗ osSharedInv (L := L) R -∗
      crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V -∗
      dirFields L xs sd J0 h -∗
      (⌜xs = snap.snapDirNames⌝ ∨
       ⌜xs = snap.snapDirNames ++ defragTmpList⌝ ∗ (osPathS (L := L) R sd DFrac.discard J -∗ tmpRead Q L L' D tt V R J E)) ={E}=∗
      ⌜J0 = J⌝ ∗ crashRest Q (gooseOsGS (L := L)) (gooseOsGS (L := L')) D tt V ∗
      dirFields L xs sd J0 h ∗ osPathS (L := L) R sd DFrac.discard J ∗
      ⌜namesSafeAt V J (.except snap.snapDirNames)⌝ := by
  unfold readPath dirFields
  iintro HK #Hsh Hcr ⟨%d, %R0, %q, %qc, %n, %hp, #Hos, #Hsh0, Hp, Hc, Hn, #Hlb, %hnd, %hshort⟩ Htmp
  have hd : sd = d := List.append_cancel_right (congrFun hp 0)
  subst d
  imod crashRest_roots Q L L' D tt V R R0 E hE $$ Hsh Hsh0 Hcr with ⟨%hR, Hcr⟩
  subst R0
  irevert Hp
  rw [← Qp.half_add_half q]
  iintro Hp
  icases (osPathS_frac (L := L) R sd q.half q.half J0).1 $$ Hp with ⟨Hp, Hpa⟩
  imod HK $$ Hpa with ⟨%hlookup, Hpa⟩
  have he : J0 = J := by rw [hJ] at hlookup; injection hlookup with h'; injection h' with h'; exact h'.symm
  subst J0
  imod (osPathS_persist (L := L) R sd _ J) $$ Hpa with #Hpd
  imod crashRest_region' Q L L' D tt V R [((J, .except xs, h), DFrac.own 1)] n E hE
      $$ Hsh Hcr [Hn] Hlb with ⟨%hrc, Hcr, Hcl⟩
  · unfold osClaims; iapply BigSepL.bigSepL_singleton.2; iexact Hn
  unfold osClaims
  icases BigSepL.bigSepL_singleton.1 $$ Hcl with Hn
  have hpart : namesSafeAt V J (.except xs) := by
    intro b hb
    obtain ⟨K, -, hK, hv⟩ := hrc
    have hm : ((J, .except xs, h) : Claim) ∈ [((J, .except xs, h), DFrac.own 1)].map (·.1) := by simp
    rw [hv _ hm b hb]
    have hc : ∀ xe ∈ h.ents, xe.1 < n → K xe.1 := fun xe => hK _ hm xe.1 xe.2.1 xe.2.2
    exact ⟨fun ht => hnd b hb ht K hc, hshort b hb K hc⟩
  ihave Hold : dirFields L xs sd J h $$ [Hp Hc Hn]
  · iunfold dirFields
    iexists sd, R, q.half, qc, n
    iframe Hos Hsh Hp Hc Hn Hlb
    ipureintro; exact ⟨rfl, hnd, hshort⟩
  icases Htmp with (%hfull | ⟨%hxs, Htmp⟩)
  · imodintro
    iunfold dirFields at Hold
    iframe Hold Hpd Hcr
    ipureintro; exact ⟨rfl, hfull ▸ hpart⟩
  ihave Htmp := Htmp $$ Hpd
  iunfold tmpRead at Htmp
  imod Htmp $$ Hsh Hcr with ⟨Hcr, %htmp⟩
  imodintro
  iunfold dirFields at Hold
  iframe Hold Hpd Hcr
  ipureintro
  refine ⟨rfl, ?_⟩
  intro b hb
  by_cases ht : b ∈ defragTmpList
  · exact htmp b ht
  apply hpart
  rw [hxs]
  exact fun hmem => (List.mem_append.mp hmem).elim hb ht

end Perennial.EtcdGrove.snapCrash
