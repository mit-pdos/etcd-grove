/- Lean-first (no Rocq counterpart).

# `Repair`'s update at the `.broken` file's create (law L3; `notes/wal-fsext-plan.md`, W7-W12 log,
ninth and tenth sessions)

`walBroken_osAUnc`: the atomic update `Repair` gives `os.OpenFile.specCreateTruncSncN` for
`createNewWALFile(<seg>.wal.broken, true)` in the absent-name case: the name `bt` (a `.wal.broken`
name) is created in the WAL directory's claim `(j, .except X, hj)`, whose halves are the program's
(out, `(j, .except X) ∈ o.D`, with the key `walDirKey dir j X`) and the invariant's. As `walCut_osAUnc`
(`CutAu.lean`): the program keeps a quarter of its half in the update (`walBrokenP`), to agree with
the invariant's at the opening; the call gets the other quarter.

* *Opening*: opens `walInv`, finds the key's claim (`DirKeysOk`: once among the invariant's), agrees
  with the program's, hands out the invariant's half with the quarter.
* *Abort*, or a commit with no effect: closed again; the program's resources back.
* *Commit* (the create logged at `x` by a call begun at `s0`, the file `i`): the claim's history
  logged at `bt` (`replClaim`), every pure conjunct kept (`brokenCommit_pure`, over `brokenHist_pure`:
  `bt` is in the claim and in no other claim of `j`, `DirClaimExcl`), `walParked` unchanged (the
  claim is out, its element `emp` either way: `walParked_replOut`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BrokenPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutAu
public import Spec.os.OpenFileTruncSN

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section pure
variable [GooseExts]

/-- A `.wal.broken` name is not a `.wal` name. -/
theorem walNameP_broken {b : GoString} (hb : go!".wal.broken" <:+ b) : walNameP b = false := by
  unfold walNameP
  apply decide_eq_false
  intro hw
  have h : go!".wal" <:+ go!".wal.broken" :=
    List.suffix_of_suffix_length_le hw hb (by decide)
  exact absurd h (by decide)

/-- A file's create writes only its own slot. -/
private theorem crEnt_writes {j j' : Ino} {b b' : GoString} {i : Ino} {s : Nat}
    (h : (crEnt j b i s).op.Writes j' b') : j' = j ∧ b' = b := by
  rcases h with h | ⟨j0, b0, h⟩
  · simp only [crEnt, MetaOp.slots, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at h
    exact h
  · cases h

/-- **The pure facts after the create of a non-`.wal` name `bt` (not left out, `hbX`) in a keyed WAL
directory's claim** (`brokenHist_pure` with the create's entry): the key gives the claim (once, exclusive
on all its names: `DirClaimsOk`), so `bt` is in it and in no other claim of `j`. (Until 2026-12-04 for a
`.wal.broken` name only; from 2026-12-04 to 12-08 the WAL probe's `.touch` was the other.) -/
theorem brokenCommit_pure {C : WalCodec} {Mr : WalMarshal} {R : Roots} {jr : Ino} {s : AbsDiskState}
    {Ls : GMap GoString WalLay} {cl : List Claim} {n : Nat}
    {CR : GMap GoString (NameSet × NamesH × Ino)} {K : GMap GoString (Ino × List GoString)}
    {cp : Option GoString} {dir : GoString} {j : Ino} {X : List GoString} {hj : NamesH}
    {x s0 : Nat} {i : Ino} {bt : GoString}
    (hW : WalsOk C Mr R jr s Ls cl n) (hWC : WalsCreateOk jr cl) (hCO : CreatingOk jr cl CR)
    (hAN : AbsentNone s jr cl n) (hNm : WalsNamed Ls cl n)
    (hDK : DirKeysOk C Mr jr s Ls cl n K cp) (hAt : WalsAt jr Ls cl)
    (hK : K !! dir = some (j, X)) (hcl : (j, NameSet.except X, hj) ∈ cl)
    (hbX : bt ∉ X) (hbtw : walNameP bt = false) (hcur : hj.cur !! bt = none) (hs : hj.next ≤ s0)
    (hsx : s0 ≤ x) :
    let cl' := replClaim (j, .except X, hj)
      (j, .except X, hj.log x (crEnt j bt i s0) (<[bt := .file i]> hj.cur)) cl
    WalsOk C Mr R jr s Ls cl' n ∧ WalsCreateOk jr cl' ∧ CreatingOk jr cl' CR ∧
      AbsentNone s jr cl' n ∧ WalsNamed Ls cl' n ∧ DirKeysOk C Mr jr s Ls cl' n K cp ∧
      WalsAt jr Ls cl' := by
  classical
  obtain ⟨lay, hj1, hl, hlj, hjjr, hX, honce, hcoh, hexcl⟩ := hDK.1 dir j X hK
  subst hlj
  have hD1 : DirClaimOk jr cl lay.j X hj1 := ⟨hjjr, hX, honce, hcoh, hexcl⟩
  obtain ⟨-, hje⟩ := hD1.eq_of_mem hX hcl
  subst hje
  obtain ⟨X2, hj2, hD2, hx2⟩ := hDK.2.2 dir lay hl
  obtain ⟨hXe, hje2⟩ := hD2.eq_of_mem hX hcl
  rw [← hXe, ← hje2] at hx2
  have hcoh' : ClaimCoh (hj.log x (crEnt lay.j bt i s0) (<[bt := .file i]> hj.cur)) lay.j
      (.except X) :=
    claimCoh_log hj lay.j _ x _ _ hcoh (Nat.le_trans hs hsx) (fun b _ hnw => by
      rw [GMap.lookup_insert_ne]
      rintro rfl
      exact hnw (Or.inl (by simp [crEnt, MetaOp.slots])))
  exact brokenHist_pure hW hWC hCO hAN hNm hDK hAt hK hl honce hcoh'
    (fun b hb => by
      rw [GMap.lookup_insert_ne]
      rintro rfl
      rw [hbtw] at hb; cases hb)
    hs (fun b _ hw => (crEnt_writes hw).2) hcur
    (fun c' hc' hne hcj => hx2.2 c' hc' hne hcj bt hbX) hbtw
    (fun J => by rw [GMap.lookup_insert]; simp)

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- **A claim out of `walParked` replaced by one of the same directory and names, its new name `bt`
lent** (`Repair`'s create of `bt`): its parked element `emp` before and after; the entries changed only
at `bt`, absent before, and `bt` lent (`lendKey`, in the record of what is out), so its others are
the same; no other WAL directory claim of its directory (`DirClaimOk`'s exclusivity). -/
theorem walParked_lendNew (Ls : GMap GoString WalLay) (l1 l2 : List Claim) (c c' : Claim)
    (F : GMap Ino SegFl) (o : WalOut) (bt : GoString) (hkey : c'.1 = c.1 ∧ c'.2.1 = c.2.1)
    (hD : (c.1, c.2.1) ∈ o.D) (hbt : c.2.2.cur !! bt = none)
    (hcur : ∀ b, b ≠ bt → c'.2.2.cur !! b = c.2.2.cur !! b)
    (hoth : ∀ c1 ∈ l1 ++ l2, WalDirClaimOf Ls c1 → c1.1 ≠ c.1) :
    ⊢ walParked (L := L) (W := W) Ls (l1 ++ c :: l2) F -∗ walOutFrag (W := W) o ==∗
      walParked (L := L) (W := W) Ls (l1 ++ c' :: l2) F ∗
        walOutFrag (W := W) (o.addClaim (lendKey c.1 bt)) := by
  unfold walParked
  iintro ⟨%bf, %o', Ha, Hoa, %hb, Hs, Hc, Ht, Hw⟩ Hf
  icases walOut_agree (W := W) o' o $$ Hoa Hf with %ho
  subst ho
  imod walOut_set (W := W) o' o' (o'.addClaim (lendKey c.1 bt)) rfl $$ Hoa Hf with ⟨Hoa, Hf⟩
  imodintro
  iframe Hf
  iexists bf, o'.addClaim (lendKey c.1 bt)
  dsimp only [WalOut.addClaim]
  iframe Ha Hoa Hs Ht
  isplitr
  · ipureintro; exact hb
  have hPk : ∀ x : Claim, ParkedClaim Ls (lendKey c.1 bt :: o'.D) x ↔ ParkedClaim Ls o'.D x := by
    intro x
    unfold ParkedClaim
    constructor
    · rintro ⟨hx, hxD⟩; exact ⟨hx, fun hm => hxD (List.mem_cons_of_mem _ hm)⟩
    · rintro ⟨hx, hxD⟩
      refine ⟨hx, fun hm => hxD ?_⟩
      rcases List.mem_cons.1 hm with he | hm
      · obtain ⟨-, -, -, -, X, hX, -⟩ := hx
        simp only [lendKey, Prod.mk.injEq] at he
        rw [hX] at he; cases he.2
      · exact hm
  isplitl [Hc]
  · icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hc with ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨-, H2⟩
    iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
    isplitl [H1]
    · iapply BigSepL.bigSepL_mono (fun {k x} _ => ?_) $$ H1
      simp only [propext (hPk x)]
      exact .rfl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitr
    · have e : ¬ ParkedClaim Ls (lendKey c.1 bt :: o'.D) c' := fun h =>
        h.2 (List.mem_cons_of_mem _ (by rw [hkey.1, hkey.2]; exact hD))
      rw [if_neg e]
      iempintro
    · iapply BigSepL.bigSepL_mono (fun {k x} _ => ?_) $$ H2
      simp only [propext (hPk x)]
      exact .rfl
  · iapply walOthersL_repl (L := L)
      (fun c1 hc1 h1 => ⟨h1, othersOf_lend_ne (hoth c1 hc1 h1)⟩)
      (fun h1 => ⟨(walDirClaimOf_key hkey.1 hkey.2).1 h1, by
        rw [hkey.1]; exact othersOf_lend hbt hcur⟩) $$ Hw

end iris

section au
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- **What `Repair` holds for the `.broken` create's update**: the directory's key, a quarter of
the WAL directory's claim (the call has another), the handle's record of what is out (the claim
among it). -/
def walBrokenP (dir : GoString) (I : GMap GoString Nat) (j : Ino) (X : List GoString) (hj : NamesH)
    (o : WalOut) : IProp GF :=
  iprop(walDirKey (W := W) dir (incOf I dir) j X ∗ walLockedTokI (W := W) I ∗
    osNames j (.except X) (DFrac.own qQuarter) hj ∗ walOutFrag (W := W) o)

/-- **What `Repair` gets from the update**: with no effect, what it held; after the create of `bt`
(the file `i`, logged at `x` by a call begun at `s0`), its quarter of the claim at the new history and
`bt` lent (`lendKey`: the new file is the program's until it gives it back, `walOthers_unlend`). -/
def walBrokenQ (dir : GoString) (I : GMap GoString Nat) (j : Ino) (X : List GoString) (hj : NamesH)
    (o : WalOut) (bt : GoString) : Option (Nat × Nat × Ino) → IProp GF
  | none => walBrokenP (W := W) dir I j X hj o
  | some (x, s0, i) => iprop(walDirKey (W := W) dir (incOf I dir) j X ∗ walLockedTokI (W := W) I ∗
      osNames j (.except X) (DFrac.own qQuarter) (hj.log x (crEnt j bt i s0) (<[bt := .file i]> hj.cur)) ∗
      walOutFrag (W := W) (o.addClaim (lendKey j bt)))

/-- **The update for `os.OpenFile.specCreateTruncSncN` of a non-`.wal` name** (see the file header):
the name `bt` not left out of the claim (`hbX`), the claim out (`hoD`). `Repair`'s `.broken` file
(`walBroken_osAUnc`); the WAL probe's `.touch` from 2026-12-04 to 12-08 (now `WalFs.walTouch_lend`). -/
theorem walCreateOther_osAUnc (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (I : GMap GoString Nat) (j : Ino) (X : List GoString) (hj : NamesH) (o : WalOut)
    (bt : GoString) (hoD : (j, NameSet.except X) ∈ o.D) (hbX : bt ∉ X) (hbtw : walNameP bt = false) :
    ⊢ walInv (W := W) C Mr R jr r -∗ walBrokenP (W := W) dir I j X hj o -∗
      osAUnc (osNames j (.except X) (DFrac.own ((1 : Qp).half + qQuarter)) hj)
        (crOutN j (.except X) bt hj (DFrac.own ((1 : Qp).half + qQuarter)))
        (walBrokenQ (W := W) dir I j X hj o bt) := by
  iintro #Hinv HP
  iapply osAUnc_coiter _ _ _ (walBrokenP (W := W) dir I j X hj o) $$ [] HP
  iintro !> HP
  unfold osAUncPre
  iintro Hnc
  imod walInv_open C Mr R jr r osAuMask walN_sub_au $$ Hinv Hnc with ⟨Hb, Hnc, Hcl⟩
  rw [show osAuMask \ (↑walN : CoPset) = walAuMask from rfl]
  icases Hb with ⟨%s, Hb⟩
  unfold walBrokenP
  icases HP with ⟨#Hkey, HlI, Hq, Ho⟩
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl0, #Hcm, Hlays, %Hok, %Hco, ⟨%CR, Hcra, %Hcro⟩,
    Htl, %Han, %Hnm, Hpk, ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  icases walDirKey_lookupL K dir j X I $$ Hdk Hkey HlI with %HK
  obtain ⟨lay1, hj1, hl1, hj1j, hjjr, hXw, honce, hcoh, hexcl⟩ := Hdko.1 dir j X HK
  obtain ⟨l1, l2, hcl, hn1, hn2⟩ := honce
  subst hcl
  icases (osClaims_split _ _ _ _).1 $$ Hcl0 with ⟨Hl1, Hα, Hl2⟩
  icases osNames_agree j (.except X) _ _ hj1 hj $$ Hα Hq with %Hhj
  subst Hhj
  ihave Hw := (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).2 $$ [Hα Hq]
  · iframe Hα Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ walAuMask from
    Std.LawfulSet.empty_subset)) with Hcl'
  imodintro
  iframe Hw Hnc
  isplit
  · -- abort
    iintro Hw
    icases (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hw with ⟨Hα, Hq⟩
    imod Hcl'
    imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
    · iexists s
      iexists Ls, l1 ++ (j, NameSet.except X, hj1) :: l2, n, F
      iframe Hg Hcm Hlays Htl Hpk
      isplitr
      · ipureintro; exact Har
      isplitl [Hl1 Hα Hl2]
      · iapply (osClaims_split _ _ _ _).2
        iframe Hl1 Hα Hl2
      isplitr
      · ipureintro; exact Hok
      isplitr
      · ipureintro; exact Hco
      isplitl [Hcra]
      · iexists CR
        iframe Hcra
        ipureintro; exact Hcro
      isplitr
      · ipureintro; exact Han
      isplitr
      · ipureintro; exact Hnm
      isplitl [Hdk Hcp]
      · iexists K, cp
        iframe Hdk Hcp
        ipureintro; exact Hdko
      iframe Hnms; ipureintro; exact ⟨HAt, Hbd⟩
    imodintro
    dsimp only [walBrokenP]
    iframe Hkey HlI Hq Ho
  · iintro %oc Hβ
    rcases oc with _ | ⟨x, s0, i⟩
    · -- no effect: as the abort
      simp only [crOutN]
      icases (osNames_frac j (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hβ with ⟨Hα, Hq⟩
      imod Hcl'
      imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists Ls, l1 ++ (j, NameSet.except X, hj1) :: l2, n, F
        iframe Hg Hcm Hlays Htl Hpk
        isplitr
        · ipureintro; exact Har
        isplitl [Hl1 Hα Hl2]
        · iapply (osClaims_split _ _ _ _).2
          iframe Hl1 Hα Hl2
        isplitr
        · ipureintro; exact Hok
        isplitr
        · ipureintro; exact Hco
        isplitl [Hcra]
        · iexists CR
          iframe Hcra
          ipureintro; exact Hcro
        isplitr
        · ipureintro; exact Han
        isplitr
        · ipureintro; exact Hnm
        isplitl [Hdk Hcp]
        · iexists K, cp
          iframe Hdk Hcp
          ipureintro; exact Hdko
        iframe Hnms; ipureintro; exact ⟨HAt, Hbd⟩
      imodintro
      dsimp only [walBrokenQ, walBrokenP]
      iframe Hkey HlI Hq Ho
    · imod Hcl'
      simp only [crOutN]
      icases Hβ with ⟨%hcs, Hlog, Hwn⟩
      unfold osLogged
      icases Hlog with ⟨%hsx, -, -⟩
      simp only [crEnt] at hsx
      icases (osNames_frac j (.except X) (1 : Qp).half qQuarter _).1 $$ Hwn with ⟨Hαn, Hqn⟩
      have hcl : (j, NameSet.except X, hj1) ∈ l1 ++ (j, NameSet.except X, hj1) :: l2 := by simp
      obtain ⟨hok', hwc', hco', han', hnm', hdko', hat'⟩ := brokenCommit_pure (i := i)
        Hok Hco Hcro Han.1 Hnm Hdko HAt HK hcl hbX hbtw hcs.1 hcs.2 hsx
      have hoth : ∀ c1 ∈ l1 ++ l2, WalDirClaimOf Ls c1 → c1.1 ≠ j := by
        rintro c1 hc1 ⟨-, -, -, -, X1, hX1, hX1w⟩ hj
        have hne : c1 ≠ (j, NameSet.except X, hj1) := by
          rintro rfl
          rcases List.mem_append.1 hc1 with h | h
          · exact hn1 h
          · exact hn2 h
        refine hexcl c1 (List.mem_append.2 ((List.mem_append.1 hc1).imp id
          (List.mem_cons_of_mem _))) hne hj go!".wal" walNameP_dotWal ?_
        rw [hX1]; show go!".wal" ∉ X1; intro hm; have h := hX1w _ hm
        rw [walNameP_dotWal] at h; cases h
      imod walParked_lendNew Ls l1 l2 (j, NameSet.except X, hj1)
        (j, NameSet.except X, hj1.log x (crEnt j bt i s0) (<[bt := .file i]> hj1.cur)) F o bt
        ⟨rfl, rfl⟩ hoD hcs.1 (fun b hb => GMap.lookup_insert_ne _ _ (Ne.symm hb)) hoth $$ Hpk Ho
        with ⟨Hpk, Ho⟩
      imod Hcl $$ [Hg Hl1 Hαn Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists Ls, replClaim (j, NameSet.except X, hj1)
            (j, NameSet.except X, hj1.log x (crEnt j bt i s0) (<[bt := .file i]> hj1.cur))
            (l1 ++ (j, NameSet.except X, hj1) :: l2), n, F
        iframe Hg Hcm Hlays Htl
        isplitr
        · ipureintro; exact Har
        isplitl [Hl1 Hαn Hl2]
        · rw [replClaim_split hn1 hn2]
          iapply (osClaims_split _ _ _ _).2
          iframe Hl1 Hl2 Hαn
        isplitr
        · ipureintro; exact hok'
        isplitr
        · ipureintro; exact hwc'
        isplitl [Hcra]
        · iexists CR
          iframe Hcra
          ipureintro; exact hco'
        isplitr
        · ipureintro; exact ⟨han', Han.2⟩
        isplitr
        · ipureintro; exact hnm'
        isplitl [Hpk]
        · rw [replClaim_split hn1 hn2]; iexact Hpk
        isplitl [Hdk Hcp]
        · iexists K, cp
          iframe Hdk Hcp
          ipureintro; exact hdko'
        iframe Hnms; ipureintro; exact ⟨hat', Hbd⟩
      imodintro
      dsimp only [walBrokenQ]
      iframe Hkey HlI Hqn Ho

/-- **`Repair`'s update for `os.OpenFile.specCreateTruncSncN`** (see the file header): the name `bt`
a `.wal.broken` name, the claim out (`hoD`); the key's left-out names are the pipeline's
(`walDirKey_tmps`), no `.wal.broken` name. -/
theorem walBroken_osAUnc (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (I : GMap GoString Nat) (j : Ino) (X : List GoString) (hj : NamesH) (o : WalOut)
    (bt : GoString) (hoD : (j, NameSet.except X) ∈ o.D) (hbt : go!".wal.broken" <:+ bt) :
    ⊢ walInv (W := W) C Mr R jr r -∗ walBrokenP (W := W) dir I j X hj o -∗
      osAUnc (osNames j (.except X) (DFrac.own ((1 : Qp).half + qQuarter)) hj)
        (crOutN j (.except X) bt hj (DFrac.own ((1 : Qp).half + qQuarter)))
        (walBrokenQ (W := W) dir I j X hj o bt) := by
  iintro #Hinv HP
  unfold walBrokenP
  icases HP with ⟨#Hkey, HlI, Hq, Ho⟩
  icases walDirKey_tmps (W := W) dir _ j X $$ Hkey with %hX
  have hbX : bt ∉ X := fun hm => walTmps_not_broken bt (hX ▸ hm) hbt
  iapply walCreateOther_osAUnc C Mr R jr r dir I j X hj o bt hoD hbX (walNameP_broken hbt) $$ Hinv
  unfold walBrokenP
  iframe Hkey HlI Hq Ho

end au

end WalFs
end EtcdGrove
end Perennial

end
