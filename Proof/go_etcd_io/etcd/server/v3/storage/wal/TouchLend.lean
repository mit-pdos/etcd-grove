/- Lean-first (no Rocq counterpart).

# The WAL directory's `.touch` lent to `fileutil.IsDirWriteable` (hNS H7, N2-os item 5 rev. 9, 2b)

`bootstrap`'s `fileutil.IsDirWriteable(cfg.WALDir())` probes the directory of a present WAL, the WAL unlocked
(`bootstrapWalDirWriteable`, `RestartWalProbeLent`). The probe's name `.touch` is in the WAL directory's claim
`(J, .except X, hJ)` (`X = walTmps`), which the WAL invariant (`walInv`) keeps. `IsDirWriteable.spec` borrows
the claim's steps from a lender (`osNamesLend J N r (touchOk J) Ld`); this file is that lender, and the pin and
release around the call:

* `touchOutAt J X v`: what is out while the probe runs, the claim and, when `.touch` names something (`v`), the
  name lent (`lendKey`): the invariant's others (`walOthersL`) never own the probe's file while the probe runs.
* `walTouchLd`: the lender's state (`Ld`): the directory's key, the incarnation, a quarter of the claim, the record
  `touchOutAt` at the claim's `.touch`, and no directory there.
* `walTouch_lend`: the lender at `r = ½ + ¼` (the invariant's half and the lender's quarter; the caller keeps the
  other quarter, `q = ¼`): a lent step of `touchOk` (one entry writing `.touch` only, begun after the claim's last
  and logged after its start, the names it does not write unchanged, no directory at `.touch`) is committed in the
  invariant (`touchCommit_pure`, over the purge's `nonwalHist_pure`) and in its parked resources
  (`walParked_relend`: `lendKey` follows `.touch`).
* `walTouch_pin`: the pin (`walInv_existStartNc`, the caller's crash-aware update fired at once), the path
  (`walInv_dirPath`), the leftover `.touch` lent (`walTouch_lendStart`); and the release, a wand: the lent file
  given back (`walTouch_unlendEnd`), the claim joined and put back, the lock released (`touch_release`).

Until 2026-12-08 the probe had a second, WAL-level spec over the WAL invariant (`IsDirWriteableWal.lean`), deleted
for one canonical spec (decision (c), coordinator-E #84).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ExistPin
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NameClaims
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.BrokenLend
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PurgeOther
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PurgeCommitPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CutCommitLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RepairPre
public import Proof.os.NamesLend
public import Perennial.GooseLang.NotCrashed

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section pure
variable [GooseExts]

theorem touch_walNameP : walNameP go!".touch" = false := by decide

theorem touch_notTmps : go!".touch" ∉ walTmps := by decide

theorem touch_quarter_three : qQuarter + ((1 : Qp).half + qQuarter) = 1 := by
  apply Subtype.ext
  show (1 : Rat) / 2 / 2 + ((1 : Rat) / 2 + (1 : Rat) / 2 / 2) = 1
  grind

theorem touch_quarter_half : qQuarter + qQuarter = (1 : Qp).half := Qp.half_add_half _

/-- The record of what is out while the probe holds the WAL directory's claim. -/
abbrev touchOut (J : Ino) (X : List GoString) : WalOut := WalOut.empty.addClaim (J, .except X)

theorem touchOut_lend (J : Ino) (X : List GoString) (b : GoString) : lendKey J b ∉ (touchOut J X).D := by
  simp [touchOut, WalOut.addClaim, WalOut.empty, lendKey]

/-- **What is out while the probe runs** (see the file header): the claim, and `.touch` lent when it names
something. -/
def touchOutAt (J : Ino) (X : List GoString) : Option Node → WalOut
  | none => touchOut J X
  | some _ => (touchOut J X).addClaim (lendKey J go!".touch")

theorem touchOutAt_O (J : Ino) (X : List GoString) (v : Option Node) : (touchOutAt J X v).O = [] := by
  cases v <;> rfl

theorem touchOutAt_T (J : Ino) (X : List GoString) (v : Option Node) : (touchOutAt J X v).T = [] := by
  cases v <;> rfl

theorem touchOutAt_claim (J : Ino) (X : List GoString) (v : Option Node) :
    (J, NameSet.except X) ∈ (touchOutAt J X v).D := by
  cases v <;> simp [touchOutAt, touchOut, WalOut.addClaim, WalOut.empty, lendKey]

theorem touchOutAt_lend (J : Ino) (X : List GoString) (v : Option Node) (j : Ino) (b : GoString) :
    lendKey j b ∈ (touchOutAt J X v).D ↔ j = J ∧ b = go!".touch" ∧ v.isSome = true := by
  cases v <;> simp [touchOutAt, touchOut, WalOut.addClaim, WalOut.empty, lendKey]

theorem touchOutAt_except (J : Ino) (X : List GoString) (v : Option Node) (j : Ino) (X1 : List GoString) :
    (j, NameSet.except X1) ∈ (touchOutAt J X v).D ↔ j = J ∧ X1 = X := by
  cases v <;> simp [touchOutAt, touchOut, WalOut.addClaim, WalOut.empty, lendKey]

/-- The parked claims do not see what `.touch` holds. -/
theorem parked_touchOutAt (Ls : GMap GoString WalLay) (J : Ino) (X : List GoString) (v v' : Option Node)
    (x : Claim) : ParkedClaim Ls (touchOutAt J X v').D x ↔ ParkedClaim Ls (touchOutAt J X v).D x := by
  unfold ParkedClaim
  constructor
  · rintro ⟨hx, hxD⟩
    refine ⟨hx, fun hm => hxD ?_⟩
    obtain ⟨-, -, -, -, X1, hX1, -⟩ := hx
    rw [hX1] at hm ⊢
    exact (touchOutAt_except J X v' _ _).2 ((touchOutAt_except J X v _ _).1 hm)
  · rintro ⟨hx, hxD⟩
    refine ⟨hx, fun hm => hxD ?_⟩
    obtain ⟨-, -, -, -, X1, hX1, -⟩ := hx
    rw [hX1] at hm ⊢
    exact (touchOutAt_except J X v _ _).2 ((touchOutAt_except J X v' _ _).1 hm)

/-- **The pure facts after a lent step of the probe** (see the file header): one entry `e` logged at `x` in the keyed
WAL directory's claim `(j, .except X, hj)`, writing `.touch` only (not left out), begun after the claim's last entry
and logged after its start, the names it does not write unchanged, no directory at `.touch` before or after. -/
theorem touchCommit_pure {C : WalCodec} {Mr : WalMarshal} {R : Roots} {jr : Ino} {s : AbsDiskState}
    {Ls : GMap GoString WalLay} {cl : List Claim} {n : Nat}
    {CR : GMap GoString (NameSet × NamesH × Ino)} {K : GMap GoString (Ino × List GoString)}
    {cp : Option GoString} {dir : GoString} {j : Ino} {X : List GoString} {hj : NamesH}
    {x : Nat} {e : LogEntry} {c : Ents}
    (hW : WalsOk C Mr R jr s Ls cl n) (hWC : WalsCreateOk jr cl) (hCO : CreatingOk jr cl CR)
    (hAN : AbsentNone s jr cl n) (hNm : WalsNamed Ls cl n)
    (hDK : DirKeysOk C Mr jr s Ls cl n K cp) (hAt : WalsAt jr Ls cl)
    (hK : K !! dir = some (j, X)) (hc0 : ClaimOnce (j, .except X, hj) cl)
    (hbN : go!".touch" ∉ X) (hs : hj.next ≤ e.start) (hsx : e.start ≤ x)
    (hwr : ∀ b, e.op.Writes j b → b = go!".touch") (hag : ∀ b, ¬ e.op.Writes j b → c !! b = hj.cur !! b)
    (hnd : ∀ J', c !! go!".touch" ≠ some (.dir J')) (hod : ∀ J', hj.cur !! go!".touch" ≠ some (.dir J')) :
    let cl' := replClaim (j, .except X, hj) (j, .except X, hj.log x e c) cl
    WalsOk C Mr R jr s Ls cl' n ∧ WalsCreateOk jr cl' ∧ CreatingOk jr cl' CR ∧
      AbsentNone s jr cl' n ∧ WalsNamed Ls cl' n ∧ DirKeysOk C Mr jr s Ls cl' n K cp ∧
      WalsAt jr Ls cl' := by
  classical
  obtain ⟨lay, hj1, hl, hlj, hjjr, hX, honce, hcoh, hexcl⟩ := hDK.1 dir j X hK
  subst hlj
  have hcl : (lay.j, NameSet.except X, hj) ∈ cl := claimOnce_mem hc0
  have hD1 : DirClaimOk jr cl lay.j X hj1 := ⟨hjjr, hX, honce, hcoh, hexcl⟩
  obtain ⟨-, hje⟩ := hD1.eq_of_mem hX hcl
  subst hje
  obtain ⟨X2, hj2, hD2, hx2⟩ := hDK.2.2 dir lay hl
  obtain ⟨hXe, hje2⟩ := hD2.eq_of_mem hX hcl
  rw [← hXe, ← hje2] at hx2
  have hbt' : ∀ b, (NameSet.except X).Mem b → e.op.Writes lay.j b → b = go!".touch" :=
    fun b _ hw => hwr b hw
  have hothers : ∀ c' ∈ cl, c' ≠ (lay.j, NameSet.except X, hj) → c'.1 = lay.j →
      ¬ c'.2.1.Mem go!".touch" := fun c' hc hne hcj => hx2.2 c' hc hne hcj _ hbN
  have hcoh' : ClaimCoh (hj.log x e c) lay.j (.except X) :=
    claimCoh_log hj lay.j _ x e c hcoh (Nat.le_trans hs hsx) (fun b _ hnw => hag b hnw)
  have hc : ∀ b, walNameP b = true → c !! b = hj.cur !! b := by
    intro b hb
    refine hag b (fun hw => ?_)
    rw [hwr b hw, touch_walNameP] at hb
    cases hb
  exact nonwalHist_pure hW hWC hCO hAN hNm hDK hAt hK hl hc0 hcoh' hc
    (fun b _ hw J => by rw [hwr b hw]; exact hnd J)
    (nonWalCrash_rm hcl hcoh hs hbt' hothers touch_walNameP)
    (fun hdo => by
      rcases hv : hj.cur !! go!".touch" with _ | v
      · exact dirsOk_cut hdo hcl hcoh hs hbt' hv hothers
      · cases v with
        | file i => exact dirsOk_purge hdo hcl hcoh hs hbt' hv hothers
        | dir J' => exact absurd hv (hod J'))
    (fun hjjr' han => absentNone_purge han hjjr' hcl hcoh hs hbt' hothers)

end pure

section parked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- The probe's claim's others: the same before and after a step changing `.touch` only (lent iff present). -/
theorem othersOf_touchOutAt {J : Ino} {X : List GoString} {E E' : Ents}
    (hE : ∀ b, b ≠ go!".touch" → E' !! b = E !! b) :
    othersOf (touchOutAt J X (E' !! go!".touch")).D J E' = othersOf (touchOutAt J X (E !! go!".touch")).D J E := by
  apply GMap.ext; intro b
  show othersOf _ J E' !! b = othersOf _ J E !! b
  rw [othersOf_lookup, othersOf_lookup]
  by_cases hb : b = go!".touch"
  · subst hb
    cases h1 : E' !! go!".touch" <;> cases h2 : E !! go!".touch" <;>
      simp [touchOutAt_lend, h1, h2]
  · simp only [touchOutAt_lend, hb, false_and, and_false, not_false_eq_true, and_true]
    rw [hE b hb]

/-- Another directory's others: the same whatever `.touch` holds. -/
theorem othersOf_touchOutAt_ne {J j : Ino} {X : List GoString} (v v' : Option Node) (E : Ents) (hj : j ≠ J) :
    othersOf (touchOutAt J X v').D j E = othersOf (touchOutAt J X v).D j E :=
  othersOf_congrD E (fun b => by simp [touchOutAt_lend, hj])

/-- **A WAL directory claim out of `walParked` replaced, the record of what is out changed** at its lent names only:
the same parked claims (`hPk`), the same others for every WAL directory claim (`hothO`, `hcO`). -/
theorem walParked_relend (Ls : GMap GoString WalLay) (l1 l2 : List Claim) (F : GMap Ino SegFl) (o o2 : WalOut)
    (hO : o2.O = o.O) (hT : o2.T = o.T) (c c' : Claim) (hkey : c'.1 = c.1 ∧ c'.2.1 = c.2.1)
    (hPk : ∀ x, ParkedClaim Ls o2.D x ↔ ParkedClaim Ls o.D x) (hD : (c.1, c.2.1) ∈ o.D)
    (hothO : ∀ c1 ∈ l1 ++ l2, WalDirClaimOf Ls c1 →
      othersOf o2.D c1.1 c1.2.2.cur = othersOf o.D c1.1 c1.2.2.cur)
    (hcO : othersOf o2.D c'.1 c'.2.2.cur = othersOf o.D c.1 c.2.2.cur) :
    ⊢ walParked (L := L) (W := W) Ls (l1 ++ c :: l2) F -∗ walOutFrag (W := W) o ==∗
      walParked (L := L) (W := W) Ls (l1 ++ c' :: l2) F ∗ walOutFrag (W := W) o2 := by
  rcases o with ⟨O, D, T⟩
  rcases o2 with ⟨O2, D2, T2⟩
  simp only at hO hT
  subst hO hT
  unfold walParked
  iintro ⟨%bf, %o', Ha, Hoa, %hb, Hs, Hc, Ht, Hw⟩ Hf
  icases walOut_agree (W := W) o' _ $$ Hoa Hf with %ho
  subst ho
  imod walOut_set (W := W) ⟨O2, D, T2⟩ ⟨O2, D, T2⟩ ⟨O2, D2, T2⟩ rfl $$ Hoa Hf with ⟨Hoa, Hf⟩
  imodintro
  iframe Hf
  iexists bf, ⟨O2, D2, T2⟩
  iframe Ha Hoa Hs Ht
  isplitr
  · ipureintro; exact hb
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
    · have e : ¬ ParkedClaim Ls D2 c' := fun h =>
        ((hPk c').1 h).2 (by rw [hkey.1, hkey.2]; exact hD)
      rw [if_neg e]
      iempintro
    · iapply BigSepL.bigSepL_mono (fun {k x} _ => ?_) $$ H2
      simp only [propext (hPk x)]
      exact .rfl
  · iapply walOthersL_repl (L := L)
      (fun c1 hc1 h1 => ⟨h1, hothO c1 hc1 h1⟩)
      (fun h1 => ⟨(walDirClaimOf_key hkey.1 hkey.2).1 h1, hcO⟩) $$ Hw

end parked

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- **The lender's state** (see the file header). -/
def walTouchLd (dir : GoString) (I : GMap GoString Nat) (J : Ino) (X : List GoString) (hJ : NamesH) : IProp GF :=
  iprop(walDirKey (W := W) dir (incOf I dir) J X ∗ walIncQ (W := W) I ∗
    osNames J (.except X) (DFrac.own qQuarter) hJ ∗ walOutFrag (W := W) (touchOutAt J X (hJ.cur !! go!".touch")) ∗
    ⌜∀ J', hJ.cur !! go!".touch" ≠ some (.dir J')⌝)

/-- **The WAL invariant lends the probe's steps** (see the file header): at `½ + ¼` of the WAL directory's claim,
the invariant's half and the lender's quarter. -/
theorem walTouch_lend (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString)
    (I : GMap GoString Nat) (J : Ino) (X : List GoString) :
    ⊢ walInv (W := W) C Mr R jr r -∗
      osNamesLend J (.except X) ((1 : Qp).half + qQuarter) (touchOk J) (walTouchLd (W := W) dir I J X) := by
  iintro #Hinv
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit HLd
  iapply osAUnc_coiter _ _ _ (walTouchLd (W := W) dir I J X h) $$ [] HLd
  iintro !> HP
  unfold osAUncPre
  iintro Hnc
  imod walInv_open C Mr R jr r osAuMask walN_sub_au $$ Hinv Hnc with ⟨Hb, Hnc, Hcl⟩
  rw [show osAuMask \ (↑walN : CoPset) = walAuMask from rfl]
  icases Hb with ⟨%s, Hb⟩
  unfold walTouchLd
  icases HP with ⟨#Hkey, HIq, Hq, Ho, %hod⟩
  icases walDirKey_tmps (W := W) dir _ J X $$ Hkey with %hXt
  have hbX : go!".touch" ∉ X := by rw [hXt]; exact touch_notTmps
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %Har, Hcl0, #Hcm, Hlays, %Hok, %Hco, ⟨%CR, Hcra, %Hcro⟩,
    Htl, %Han, %Hnm, Hpk, ⟨%K, %cp, Hdk, Hcp, %Hdko⟩, %HAt, Hnms, %Hbd⟩
  icases walDirKey_lookupI K dir J X I $$ Hdk Hkey HIq with %HK
  obtain ⟨lay1, hj1, hl1, hj1j, hjjr, hXw, honce, hcoh, hexcl⟩ := Hdko.1 dir J X HK
  obtain ⟨l1, l2, hcl, hn1, hn2⟩ := honce
  subst hcl
  have hoth : ∀ c1 ∈ l1 ++ l2, WalDirClaimOf Ls c1 → c1.1 ≠ J := dirClaim_noOther hn1 hn2 hexcl
  icases (osClaims_split _ _ _ _).1 $$ Hcl0 with ⟨Hl1, Hα, Hl2⟩
  icases osNames_agree J (.except X) _ _ hj1 h $$ Hα Hq with %Hhj
  subst Hhj
  ihave Hw := (osNames_frac J (.except X) (1 : Qp).half qQuarter hj1).2 $$ [Hα Hq]
  · iframe Hα Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ walAuMask from
    Std.LawfulSet.empty_subset)) with Hcl'
  imodintro
  iframe Hw Hnc
  isplit
  · -- abort
    iintro Hw
    icases (osNames_frac J (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hw with ⟨Hα, Hq⟩
    imod Hcl'
    imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
    · iexists s
      iexists Ls, l1 ++ (J, NameSet.except X, hj1) :: l2, n, F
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
    dsimp only
    iframe Hkey HIq Hq Ho
    ipureintro; exact hod
  · iintro %o Hβ
    icases (hsplit o) $$ Hβ with ⟨%hok, Hwn, Hβ'⟩
    dsimp only
    rcases hok with he | ⟨x, e, c, he, hs, hsx, hwr, hag, hnd⟩
    · -- no entry: as the abort
      ihave Hwn : osNames J (.except X) (DFrac.own ((1 : Qp).half + qQuarter)) hj1 $$ [Hwn]
      · rw [← he]; iexact Hwn
      rw [he]
      icases (osNames_frac J (.except X) (1 : Qp).half qQuarter hj1).1 $$ Hwn with ⟨Hα, Hq⟩
      imod Hcl'
      imod Hcl $$ [Hg Hl1 Hα Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists Ls, l1 ++ (J, NameSet.except X, hj1) :: l2, n, F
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
      iframe Hβ'
      iframe Hkey HIq Hq Ho
      ipureintro; exact hod
    · -- one entry: committed
      ihave Hwn : osNames J (.except X) (DFrac.own ((1 : Qp).half + qQuarter)) (hj1.log x e c) $$ [Hwn]
      · rw [← he]; iexact Hwn
      rw [he]
      imod Hcl'
      icases (osNames_frac J (.except X) (1 : Qp).half qQuarter _).1 $$ Hwn with ⟨Hαn, Hqn⟩
      obtain ⟨hok', hco', hcro', han', hnm', hdko', hat'⟩ := touchCommit_pure (x := x) (e := e) (c := c)
        Hok Hco Hcro Han.1 Hnm Hdko HAt HK ⟨l1, l2, rfl, hn1, hn2⟩ hbX hs hsx hwr hag hnd hod
      have hE : ∀ b, b ≠ go!".touch" → (hj1.log x e c).cur !! b = hj1.cur !! b :=
        fun b hb => hag b (fun hw => hb (hwr b hw))
      imod walParked_relend Ls l1 l2 F (touchOutAt J X (hj1.cur !! go!".touch"))
          (touchOutAt J X ((hj1.log x e c).cur !! go!".touch"))
          ((touchOutAt_O _ _ _).trans (touchOutAt_O _ _ _).symm)
          ((touchOutAt_T _ _ _).trans (touchOutAt_T _ _ _).symm)
          (J, NameSet.except X, hj1) (J, NameSet.except X, hj1.log x e c) ⟨rfl, rfl⟩
          (parked_touchOutAt Ls J X _ _) (touchOutAt_claim J X _)
          (fun c1 hc1 h1 => othersOf_touchOutAt_ne _ _ _ (hoth c1 hc1 h1))
          (othersOf_touchOutAt hE) $$ Hpk Ho with ⟨Hpk, Ho⟩
      imod Hcl $$ [Hg Hl1 Hαn Hl2 Hlays Hcra Htl Hpk Hdk Hcp Hnms]
      · iexists s
        iexists Ls, replClaim (J, NameSet.except X, hj1) (J, NameSet.except X, hj1.log x e c)
            (l1 ++ (J, NameSet.except X, hj1) :: l2), n, F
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
        · ipureintro; exact hco'
        isplitl [Hcra]
        · iexists CR
          iframe Hcra
          ipureintro; exact hcro'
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
      iframe Hβ'
      iframe Hkey HIq Hqn Ho
      ipureintro; exact hnd

/-- **The leftover `.touch` lent at the pin**: the record from `touchOut` to `touchOutAt` at what the claim holds
at `.touch` (`walInv_lendOther`), with what it holds (`tmpEnt`) and no directory there. -/
theorem walTouch_lendStart (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (I : GMap GoString Nat) (J : Ino) (X : List GoString) (hj : NamesH) (dq : DFrac) :
    ⊢ walInv (L := hG.goose_localGS) (W := W) C Mr R jr r -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      walDirKey (W := W) dir (incOf I dir) J X -∗ walIncQ (W := W) I -∗
      osNames (L := hG.goose_localGS) J (.except X) dq hj -∗ walOutFrag (W := W) (touchOut J X) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ osNames (L := hG.goose_localGS) J (.except X) dq hj ∗
        walIncQ (W := W) I ∗ walOutFrag (W := W) (touchOutAt J X (hj.cur !! go!".touch")) ∗
        tmpEnt (hj.cur !! go!".touch") ∗ ⌜∀ J', hj.cur !! go!".touch" ≠ some (.dir J')⌝ := by
  iintro #Hinv Hnc #Hk HIq HJ Ho
  rcases hcur : hj.cur !! go!".touch" with _ | v
  · imodintro
    iframe Hnc HJ HIq
    isplitl [Ho]
    · simp only [touchOutAt]; iexact Ho
    isplitr
    · simp only [tmpEnt]; iempintro
    ipureintro; intro J' h; cases h
  imod walInv_lendOther C Mr R jr r ⊤ CoPset.subseteq_top dir I J X hj dq (touchOut J X) go!".touch" v
      touch_walNameP (touchOut_lend J X _) hcur $$ Hinv Hnc Hk HIq HJ Ho with ⟨Hnc, HJ, HIq, Ho, Ht⟩
  cases v with
  | dir J0 => simp only [tmpEnt]; icases Ht with ⟨⟩
  | file i =>
    imodintro
    iframe Hnc HJ HIq Ht
    isplitl [Ho]
    · simp only [touchOutAt]; iexact Ho
    ipureintro; intro J' h; cases h

/-- **The lent `.touch` given back at the release** (`walInv_unlendOther`): the record from `touchOutAt` back to
`touchOut`. -/
theorem walTouch_unlendEnd (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir : GoString) (I : GMap GoString Nat) (J : Ino) (X : List GoString) (hj : NamesH) (dq : DFrac) :
    ⊢ walInv (L := hG.goose_localGS) (W := W) C Mr R jr r -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      walDirKey (W := W) dir (incOf I dir) J X -∗ walIncQ (W := W) I -∗
      osNames (L := hG.goose_localGS) J (.except X) dq hj -∗
      walOutFrag (W := W) (touchOutAt J X (hj.cur !! go!".touch")) -∗ tmpEnt (hj.cur !! go!".touch") ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ osNames (L := hG.goose_localGS) J (.except X) dq hj ∗
        walIncQ (W := W) I ∗ walOutFrag (W := W) (touchOut J X) := by
  iintro #Hinv Hnc #Hk HIq HJ Ho Ht
  rcases hcur : hj.cur !! go!".touch" with _ | v
  · imodintro
    iframe Hnc HJ HIq
    simp only [touchOutAt]; iexact Ho
  simp only [touchOutAt]
  imod walInv_unlendOther C Mr R jr r ⊤ CoPset.subseteq_top dir I J X hj dq
      ((touchOut J X).addClaim (lendKey J go!".touch")) go!".touch" v touch_walNameP
      (by simp [WalOut.addClaim]) hcur $$ Hinv Hnc Hk HIq HJ Ho Ht with ⟨Hnc, HJ, HIq, Ho⟩
  rw [WalOut.delClaim_addClaim _ _ (touchOut_lend J X _)]
  imodintro
  iframe

/-- **The path returned, the claim put back, the lock released** (`walInv_dirPathRet`, `walInv_existEnd`), at a
program step. -/
theorem touch_release (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString)
    (I : GMap GoString Nat) (J : Ino) (X : List GoString) (hj : NamesH) (nm nm' : GoString) (q q1 : Qp)
    (hn : NamesH) (hX : ∀ b ∈ X, walNameP b = false) :
    ⊢ walInv (L := hG.goose_localGS) (W := W) walCodec Mr R jr r -∗ osSharedInv (L := hG.goose_localGS) R -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ walDirKey (W := W) dir (incOf I dir) J X -∗
      walLockedTokI (W := W) I -∗ walTailsFrag (W := W) ∅ -∗
      walNamesFragS (W := W) ⟨none, none, [(nm', q), (nm, q1)]⟩ -∗
      osPathS (L := hG.goose_localGS) R (child r nm') (DFrac.own q) J -∗
      osNames (L := hG.goose_localGS) jr (.only [nm]) (DFrac.own q1) hn -∗
      walOutFrag (W := W) (touchOut J X) -∗
      osNames (L := hG.goose_localGS) J (.except X) (DFrac.own (1 : Qp).half) hj ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walUnlockedTok (W := W) := by
  iintro #Hinv #Hsi Hnc #Hk Hl Htf Hnf Hp Hn1 Ho HJ
  imod walInv_dirPathRet walCodec Mr R jr r nm' q J [(nm', q), (nm, q1)] (by simp) $$ Hinv Hnc Hnf Hp
    with ⟨Hnc, Hnf⟩
  simp only [List.erase_cons_head]
  iapply walInv_existEnd (L := hG.goose_localGS) walCodec Mr R jr r dir J X hj nm q1 hn I hX
    $$ Hinv Hsi Hnc Hk Hl [Htf Hnf] Hn1 Ho HJ
  iframe

/-- **The pin and the release around the probe** (see the file header): from the WAL area's share (its program part
`walAreaRes`, the free lock token) and the caller's crash-aware update (`wal.Exist.spec`'s shape: fired at once,
committing the WAL's state unchanged with a WAL there), at a program step: the WAL directory `dir`'s spine, the
caller's quarter of its claim, the lender and its state, what `.touch` holds; and the release, at a program step
after the probe, giving the area's part, the token and the update's result back. -/
theorem walTouch_pin (Mr : WalMarshal) (R : Roots) (jr : Ino) (r dir nm : GoString) (ic : Nat)
    (Q : Option WalDur → IProp GF) (hin : InArea r dir nm) :
    ⊢ walAreaOk (L := hG.goose_localGS) walCodec Mr R jr r -∗ walAreaRes (L := hG.goose_localGS) (W := W) jr -∗
      walUnlockedTok (W := W) -∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ o : Option WalDur, walDirIsI (W := W) dir ic o }> @ walAuMask, ∅
          <{ walDirIsI (W := W) dir ic o, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜o ≠ none⌝ ∗
            Q o }>) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ osInv (GF := GF) ∗ osSharedInv (L := hG.goose_localGS) R ∗
      ∃ (J : Ino) (X : List GoString) (hJ : NamesH) (q : Qp) (I : GMap GoString Nat),
        ⌜go!".touch" ∉ X⌝ ∗ osPathS (L := hG.goose_localGS) R dir (DFrac.own q) J ∗
        osNames (L := hG.goose_localGS) J (.except X) (DFrac.own qQuarter) hJ ∗
        walTouchLd (W := W) dir I J X hJ ∗
        osNamesLend J (.except X) ((1 : Qp).half + qQuarter) (touchOk J) (walTouchLd (W := W) dir I J X) ∗
        tmpEnt (hJ.cur !! go!".touch") ∗
        (∀ hJ', osPathS (L := hG.goose_localGS) R dir (DFrac.own q) J -∗
          osNames (L := hG.goose_localGS) J (.except X) (DFrac.own qQuarter) hJ' -∗
          walTouchLd (W := W) dir I J X hJ' -∗ tmpEnt (hJ'.cur !! go!".touch") -∗
          notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
          notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walAreaRes (L := hG.goose_localGS) (W := W) jr ∗
            walUnlockedTok (W := W) ∗ ∃ o, Q o) := by
  iintro #Hok Hres Hu HA Hnc
  ihave #Hok' := Hok
  iunfold walAreaOk at Hok'
  icases Hok' with ⟨#Hinv, #Hos, #Hsi, -, -, -⟩
  iunfold walAreaRes at Hres
  icases Hres with ⟨%N, %h, %cl, %Wn, HN, Hsf, %a1, %a2, Hc, %a3, %a4⟩
  -- the pin: the caller's crash-aware update fired at once, committing the state unchanged (a WAL there)
  imod walInv_existStartNc (L := hG.goose_localGS) walCodec Mr R jr r dir nm N h Wn _
      (fun od => iprop(∃ o, ⌜o ≠ none⌝ ∗ Q o ∗ ⌜walOptLe o od⌝))
      (fun s => by
        iintro HA Hnc Hb
        ihave Hau := HA $$ Hnc
        imod walInvBody_existAU walCodec Mr R jr r s dir
            (fun o => iprop(notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ⌜o ≠ none⌝ ∗ Q o)) ic $$ Hau Hb
          with ⟨Hb, %o, ⟨Hnc, %hne, HQ⟩, %ho⟩
        imodintro
        iframe Hnc Hb
        iexists o
        iframe HQ
        ipureintro; exact ⟨hne, ho⟩)
      hin (a1 nm hin.1)
    $$ Hinv Hsi Hnc HA HN Hsf Hu with ⟨Hnc, HN, Hsf, %od, ⟨%o, %hne, HQ, %hoo⟩, Hcase⟩
  have hod : od ≠ none := by
    obtain ⟨d0, rfl⟩ := Option.ne_none_iff_exists'.1 hne
    obtain ⟨d', h', -⟩ := (walOptLe_some_iff _ _).1 hoo
    rw [h']; simp
  icases Hcase with (⟨%hc, -⟩ | ⟨-, %J, %X, %hj, %q1, %q2, %hn, %I, %hp, Hn1, -, #Hk, Hl, Htf, Ho, HJ⟩)
  · exact absurd hc.1 hod
  obtain ⟨-, hX, -⟩ := hp
  icases walDirKey_tmps (W := W) dir _ J X $$ Hk with %hXt
  -- a path to the WAL directory
  icases Htf with ⟨Htf, Hnf⟩
  icases walLockedTokI_incQ I $$ Hl with ⟨HIq, HlB⟩
  imod walInv_dirPath (hG := hG) walCodec Mr R jr r dir I J X [(nm, q1)] $$ Hinv Hnc Hnf Hk HIq
    with ⟨Hnc, HIq, %nm', %q, %hdn, Hnf, Hp⟩
  -- the claim's half in quarters, the leftover lent
  ihave Hn' : osNames J (.except X) (DFrac.own (qQuarter + qQuarter)) hj $$ [HJ]
  · rw [touch_quarter_half]; iexact HJ
  icases (osNames_frac J (.except X) qQuarter qQuarter hj).1 $$ Hn' with ⟨Hq1, Hq2⟩
  imod walTouch_lendStart walCodec Mr R jr r dir I J X hj (DFrac.own qQuarter) $$ Hinv Hnc Hk HIq Hq2 Ho
    with ⟨Hnc, Hq2, HIq, Ho, Ht, %hnd⟩
  ihave #HL := walTouch_lend walCodec Mr R jr r dir I J X $$ Hinv
  imodintro
  iframe Hnc Hos Hsi
  iexists J, X, hj, q, I
  isplitr
  · ipureintro; rw [hXt]; exact touch_notTmps
  iframe Hp Hq1 HL Ht
  isplitl [HIq Hq2 Ho]
  · unfold walTouchLd
    iframe Hk HIq Hq2 Ho
    ipureintro; exact hnd
  -- the release
  iintro %hJ' Hp Hq1 HLd Ht Hnc
  unfold walTouchLd
  icases HLd with ⟨-, HIq, Hq2, Ho, -⟩
  imod walTouch_unlendEnd walCodec Mr R jr r dir I J X hJ' (DFrac.own qQuarter) $$ Hinv Hnc Hk HIq Hq1 Ho Ht
    with ⟨Hnc, Hq1, HIq, Ho⟩
  ihave HJ : osNames J (.except X) (DFrac.own (1 : Qp).half) hJ' $$ [Hq1 Hq2]
  · rw [← touch_quarter_half]
    iapply (osNames_frac J (.except X) qQuarter qQuarter hJ').2
    iframe
  ihave Hl := HlB $$ HIq
  imod touch_release Mr R jr r dir I J X hJ' nm nm' q q1 hn hX
    $$ Hinv Hsi Hnc Hk Hl Htf Hnf [Hp] Hn1 Ho HJ with ⟨Hnc, Hu⟩
  · rw [← hdn]; iexact Hp
  imodintro
  iframe Hnc Hu
  isplitr [HQ]
  · iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
  iexists o; iexact HQ

end iris

end WalFs
end EtcdGrove
end Perennial

end
