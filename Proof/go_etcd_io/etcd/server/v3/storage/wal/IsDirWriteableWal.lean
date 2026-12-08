/- Lean-first (no Rocq counterpart).

# `fileutil.IsDirWriteable` of a WAL's directory (B1, `bootstrapWalDirWriteable`, option (A), 2026-12-04)

The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/IsDirWriteableWal.lean`. The probe's name `.touch`
is in the WAL directory's claim `(J, .except X, hj)` (`X = walTmps`), half the invariant's and half parked in it
while the WAL is unlocked. The steps:

* *Pin* (`walInv_existStart`, as `wal.Exist`): the lock taken, the claim's program half taken out of the
  parked state, the WAL's key; a path to the directory lent (`walInv_dirPath`). The WAL is present (the
  caller's `walDiskAtI`), so the start step takes the WAL arm.
* *The create* (`touch_writeFile`): `.touch` absent: the half split in quarters, `os.WriteFile.specEmptySncN`
  over `walCreateOther_osAUnc` (`Repair`'s `.broken` create's update, any name the claim holds that is no
  `.wal` name); the new file lent (`lendKey`) and whole. A leftover file: lent first (`walInv_lendOther`:
  the invariant's others own it whole), then `os.WriteFile.specTruncS`. A directory: the others own none.
* *Given back* (`touch_unlend`): the lent file back to the invariant's others (`walInv_unlendOther`).
* *The remove* (on success): `os.Remove.specFileSncNFmt` over the purge's update for a leftover file
  (`walPurgeOther_osAUnc`).
* *Released* (`touch_release`): the path returned (`walInv_dirPathRet`), the claim put back and the lock
  released (`walInv_existEnd`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.IsDirWriteableWal
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ExistPin
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.NameClaims
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RepairPre
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PurgeOther
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreatePure
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas
public import Spec.os.WriteFileN
public import Spec.os.WriteFileTrunc
public import Spec.os.RemoveN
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

theorem touchOut_claim (J : Ino) (X : List GoString) : (J, NameSet.except X) ∈ (touchOut J X).D := by
  simp [touchOut, WalOut.addClaim]

theorem touchOut_lend (J : Ino) (X : List GoString) (b : GoString) : lendKey J b ∉ (touchOut J X).D := by
  simp [touchOut, WalOut.addClaim, WalOut.empty, lendKey]

end pure

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]

/-- **The probe's record of what is out after the create**: as before, or with `.touch` lent, the file at
it whole. -/
def touchLent (J : Ino) (X : List GoString) (hj : NamesH) : IProp GF :=
  iprop(walOutFrag (W := W) (touchOut J X) ∨
    ∃ i, ⌜hj.cur !! go!".touch" = some (.file i)⌝ ∗
      walOutFrag (W := W) ((touchOut J X).addClaim (lendKey J go!".touch")) ∗ trFile i False)

/-- **The lent `.touch` given back** (`walInv_unlendOther`), at a program step. -/
theorem touch_unlend (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString)
    (I : GMap GoString Nat) (J : Ino) (X : List GoString) (hj : NamesH) :
    ⊢ walInv (L := hG.goose_localGS) (W := W) walCodec Mr R jr r -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      walDirKey (W := W) dir (incOf I dir) J X -∗ walIncQ (W := W) I -∗
      osNames (L := hG.goose_localGS) J (.except X) (DFrac.own (1 : Qp).half) hj -∗
      touchLent (W := W) J X hj ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walIncQ (W := W) I ∗
        osNames (L := hG.goose_localGS) J (.except X) (DFrac.own (1 : Qp).half) hj ∗
        walOutFrag (W := W) (touchOut J X) := by
  iintro #Hinv Hnc #Hk HIq HJ Hl
  unfold touchLent
  icases Hl with (Ho | ⟨%i, %hc, Ho, Ht⟩)
  · imodintro; iframe
  imod walInv_unlendOther walCodec Mr R jr r ⊤ CoPset.subseteq_top dir I J X hj (DFrac.own (1 : Qp).half)
      ((touchOut J X).addClaim (lendKey J go!".touch")) go!".touch" (.file i) touch_walNameP
      (by simp [WalOut.addClaim]) hc $$ Hinv Hnc Hk HIq HJ Ho [Ht] with ⟨Hnc, HJ, HIq, Ho⟩
  · simp only [tmpEnt]; iexact Ht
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

section wp
variable [sem : go.Semantics] [os_sem : os.Assumptions]

/-- **The probe's create** (see the file header): `os.WriteFile` of the empty `dir/.touch`, the WAL
directory's claim out (its program half at `hj`, the record `touchOut`). After it, the claim's half at a
history `hj'`, `.touch` lent or not (`touchLent`), and on success a file at `.touch`. -/
theorem touch_writeFile
    (wp_WriteFileN : os.WriteFile.specEmptySncN (GF := GF) (hG := hG))
    (wp_WriteFileT : os.WriteFile.specTruncS (GF := GF) (hG := hG))
    (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (dir : GoString) (I : GMap GoString Nat)
    (dq : DFrac) (J : Ino) (X : List GoString) (hj : NamesH) (qc : Qp) (sl : GoSlice) (dqs : DFrac)
    (perm : w32) (hXt : X = walTmps) (hpm : perm &&& W32 0o600 = W32 0o600) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ walInv (L := hG.goose_localGS) (W := W) walCodec Mr R jr r ∗
        osInv (GF := GF) ∗ osSharedInv R ∗ walDirKey (W := W) dir (incOf I dir) J X ∗ walLockedTokI (W := W) I ∗
        osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
        osNames J (.except X) (DFrac.own (1 : Qp).half) hj ∗ walOutFrag (W := W) (touchOut J X) ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (App (App (Val (@! os.WriteFile)) (Val #(child dir go!".touch"))) (Val #sl)) (Val #perm))
    {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
        sl ↦*{dqs} ([] : List w8) ∗ walLockedTokI (W := W) I ∗
        ∃ hj', osNames J (.except X) (DFrac.own (1 : Qp).half) hj' ∗ touchLent (W := W) J X hj' ∗
          ⌜err = interface.nil → ∃ i, hj'.cur !! go!".touch" = some (.file i)⌝ }} := by
  iintro %Φ ⟨#Hospkg, #Hinv, #Hos, #Hsi, #Hk, Hl, Hp, Hperm, HJ, Ho, Hsl⟩ HΦ
  have hbX : go!".touch" ∉ X := by rw [hXt]; exact touch_notTmps
  have hbN : (NameSet.except X).Mem go!".touch" := hbX
  rcases hcur : hj.cur !! go!".touch" with _ | n
  · -- absent: the create, over the update
    ihave Hn' : osNames J (.except X) (DFrac.own (qQuarter + qQuarter)) hj $$ [HJ]
    · rw [touch_quarter_half]; iexact HJ
    icases (osNames_frac J (.except X) qQuarter qQuarter hj).1 $$ Hn' with ⟨Hq1, Hq2⟩
    ihave Hau := walCreateOther_osAUnc walCodec Mr R jr r dir I J X hj (touchOut J X) go!".touch"
      (touchOut_claim J X) hbX touch_walNameP $$ Hinv [Hq2 Ho Hl]
    · unfold walBrokenP; iframe Hk Hl Hq2 Ho
    iapply wp_WriteFileN dir go!".touch" sl dqs perm R J (.except X) dq hj qQuarter
      ((1 : Qp).half + qQuarter) qc _ touch_nameOk hbN hcur touch_quarter_three hpm
      $$ [Hp Hperm Hq1 Hau Hsl]
    · iframe; iframe #
    inext
    iintro %err ⟨#Hfe, Hp, Hperm, Hsl, %o, %hok, HQ, Hout, Htr⟩
    iapply HΦ
    iframe Hfe Hp Hperm Hsl
    rcases o with _ | ⟨x, s0, i⟩
    · simp only [walBrokenQ, walBrokenP, crOutN, crTr]
      icases HQ with ⟨-, Hl, Hq2, Ho⟩
      iframe Hl
      iexists hj
      isplitl [Hout Hq2]
      · rw [← touch_quarter_half]
        iapply (osNames_frac J (.except X) qQuarter qQuarter hj).2
        iframe
      isplitl [Ho]
      · unfold touchLent; ileft; iexact Ho
      ipureintro; intro he; exact absurd (hok he) (by simp)
    · simp only [walBrokenQ, crOutN, crTr]
      icases HQ with ⟨-, Hl, Hq2, Ho⟩
      icases Hout with ⟨-, -, Hq1⟩
      have hc' : (hj.log x (crEnt J go!".touch" i s0) (<[go!".touch" := Node.file i]> hj.cur)).cur !!
          go!".touch" = some (.file i) := by
        simp [NamesH.log]
      iframe Hl
      iexists (hj.log x (crEnt J go!".touch" i s0) (<[go!".touch" := Node.file i]> hj.cur))
      isplitl [Hq1 Hq2]
      · rw [← touch_quarter_half]
        iapply (osNames_frac J (.except X) qQuarter qQuarter _).2
        iframe
      isplitl [Ho Htr]
      · unfold touchLent; iright; iexists i; iframe Ho Htr; ipureintro; exact hc'
      ipureintro; intro _; exact ⟨i, hc'⟩
  · -- a leftover: lent, then the `O_TRUNC` write
    iapply wp_notCrashed_acc _ _ rfl
    iintro Hnc
    icases walLockedTokI_incQ I $$ Hl with ⟨HIq, HlB⟩
    imod walInv_lendOther walCodec Mr R jr r ⊤ CoPset.subseteq_top dir I J X hj
        (DFrac.own (1 : Qp).half) (touchOut J X) go!".touch" n touch_walNameP (touchOut_lend J X _) hcur
      $$ Hinv Hnc Hk HIq HJ Ho with ⟨Hnc, HJ, HIq, Ho, Ht⟩
    ihave Hl := HlB $$ HIq
    imodintro
    iframe Hnc
    rcases n with i | dn
    rotate_left
    · simp only [tmpEnt]; icases Ht with ⟨⟩
    simp only [tmpEnt]
    iapply wp_WriteFileT dir go!".touch" sl dqs perm R J i (.except X) dq (DFrac.own (1 : Qp).half) hj qc
      touch_nameOk hbN hcur hpm $$ [Hp Hperm HJ Ht Hsl]
    · iframe; iframe #
    inext
    iintro %err ⟨#Hfe, Hp, Hperm, HJ, Ht, Hsl⟩
    iapply HΦ
    iframe Hfe Hp Hperm Hsl Hl
    iexists hj
    iframe HJ
    isplitl [Ho Ht]
    · unfold touchLent; iright; iexists i; iframe Ho Ht; ipureintro; exact hcur
    ipureintro; intro _; exact ⟨i, hcur⟩

end wp

end iris

end WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [W : WalGS GF]
variable [sem : go.Semantics] [os_sem : os.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- **The proof of `IsDirWriteable.specWal`** (see the WAL part's file header). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofWal (Mr : WalMarshal)
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileN : os.WriteFile.specEmptySncN (GF := GF) (hG := hG))
    (wp_WriteFileT : os.WriteFile.specTruncS (GF := GF) (hG := hG))
    (wp_Remove : os.Remove.specFileSncNFmt (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specWal (GF := GF) (hG := hG) (W := W) Mr := by
  intro R jr r dir nm ic qc Q hin hlen
  wp_start as ⟨#Hok, Hres, Hperm, Hu, HA⟩
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hok' := Hok
  iunfold WalFs.walAreaOk at Hok'
  icases Hok' with ⟨#Hinv, #Hos, #Hsi, -, -, -⟩
  iunfold walAreaRes at Hres
  icases Hres with ⟨%N, %h, %cl, %Wn, HN, Hsf, %a1, %a2, Hc, %a3, %a4⟩
  -- the pin: the caller's crash-aware update fired at the start step, committing the state unchanged (a WAL there)
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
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
  obtain ⟨hJ, hX, -⟩ := hp
  ihave %hXt := walDirKey_tmps (W := W) dir _ J X $$ Hk
  -- a path to the WAL directory
  icases Htf with ⟨Htf, Hnf⟩
  icases walLockedTokI_incQ I $$ Hl with ⟨HIq, HlB⟩
  imod walInv_dirPath (hG := hG) walCodec Mr R jr r dir I J X [(nm, q1)] $$ Hinv Hnc Hnf Hk HIq
    with ⟨Hnc, HIq, %nm', %q, %hdn, Hnf, Hp⟩
  ihave Hl := HlB $$ HIq
  iframe Hnc
  imodintro
  icases osPathS_cleanAbs_keep R dir (DFrac.own q) J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [dir, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [dir, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl]
    as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child dir go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply touch_writeFile wp_WriteFileN wp_WriteFileT Mr R jr r dir I (DFrac.own q) J X hj qc sl
      (DFrac.own 1) (W32 384) hXt (by decide) $$ [Hp Hperm Hl HJ Ho Hsl]
    as %err ⟨#Hfe, Hp, Hperm, -, Hl, %hj', HJ, Hlent, %hok⟩
  · iframe; iframe #
  -- the lent file given back
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  icases walLockedTokI_incQ I $$ Hl with ⟨HIq, HlB⟩
  imod touch_unlend Mr R jr r dir I J X hj' $$ Hinv Hnc Hk HIq HJ Hlent with ⟨Hnc, HIq, HJ, Ho⟩
  cases err with
  | ok e =>
    ihave Hl := HlB $$ HIq
    imod touch_release Mr R jr r dir I J X hj' nm nm' q q1 hn hX
      $$ Hinv Hsi Hnc Hk Hl Htf Hnf [Hp] Hn1 Ho HJ with ⟨Hnc, Hu⟩
    · rw [← hdn]; iexact Hp
    iframe Hnc
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Hfe Hperm Hu
    isplitr [HQ]
    · iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
    iexists o; iexact HQ
  | nil =>
    obtain ⟨i, hcur⟩ := hok rfl
    have hbX : go!".touch" ∉ X := by rw [hXt]; exact touch_notTmps
    have hbN : (NameSet.except X).Mem go!".touch" := hbX
    ihave Hn' : osNames J (.except X) (DFrac.own (qQuarter + qQuarter)) hj' $$ [HJ]
    · rw [touch_quarter_half]; iexact HJ
    icases (osNames_frac J (.except X) qQuarter qQuarter hj').1 $$ Hn' with ⟨Hq1, Hq2⟩
    ihave Hau := walPurgeOther_osAUnc Mr R jr r dir I J X hj' (touchOut J X) go!".touch" i
      (touchOut_claim J X) hcur touch_walNameP hbX $$ Hinv [Hq2 Ho HIq]
    · unfold walPurgeOP; iframe; iexact Hk
    iframe Hnc
    imodintro
    (try wp_auto)
    wp_bind (App (Val (@! os.Remove)) _)
    iapply wp_Remove dir go!".touch" J i (.except X) R (DFrac.own q) hj' qQuarter
        ((1 : Qp).half + qQuarter) qc _ touch_nameOk hbN hcur touch_quarter_three $$ [Hp Hperm Hq1 Hau]
    · iframe; iframe #
    inext
    iintro %rerr ⟨#Hre, Hp, Hperm, ⟨%oc, %hoc, HQ, Hout⟩, -⟩
    -- the claim's half joined, then released
    ihave HJ : ∃ hj'', osNames J (.except X) (DFrac.own (1 : Qp).half) hj'' ∗ walIncQ (W := W) I ∗
        walOutFrag (W := W) (touchOut J X) $$ [HQ Hout]
    · rcases oc with _ | ⟨x, s0⟩
      · unfold rmFileOutN
        simp only [walPurgeOQ, walPurgeOP, logOut, claimOut]
        icases HQ with ⟨-, HIq, Hq1, Ho⟩
        icases Hout with ⟨-, Hq2⟩
        iexists hj'
        iframe HIq Ho
        rw [← touch_quarter_half]
        iapply (osNames_frac J (.except X) qQuarter qQuarter hj').2
        iframe
      · unfold rmFileOutN
        simp only [walPurgeOQ, walPurgeOP, logOut, claimOut, purgeClaim]
        icases HQ with ⟨-, HIq, Hq1, Ho⟩
        icases Hout with ⟨-, Hq2⟩
        iexists hj'.log x (rmFileEnt J go!".touch" i s0) (purgeNames X go!".touch" hj')
        iframe HIq Ho
        rw [← touch_quarter_half]
        iapply (osNames_frac J (.except X) qQuarter qQuarter _).2
        iframe Hq1
        unfold purgeNames; iexact Hq2
    icases HJ with ⟨%hj'', HJ, HIq, Ho⟩
    iapply wp_notCrashed_acc _ _ rfl
    iintro Hnc
    ihave Hl := HlB $$ HIq
    imod touch_release Mr R jr r dir I J X hj'' nm nm' q q1 hn hX
      $$ Hinv Hsi Hnc Hk Hl Htf Hnf [Hp] Hn1 Ho HJ with ⟨Hnc, Hu⟩
    · rw [← hdn]; iexact Hp
    iframe Hnc
    imodintro
    (try wp_auto)
    iapply HΦ
    iframe Hre Hperm Hu
    isplitr [HQ]
    · iunfold walAreaRes; iexists N, h, cl, Wn; iframe; ipureintro; exact ⟨a1, a2, a3, a4⟩
    iexists o; iexact HQ

end proof

end EtcdGrove
end Perennial

end
