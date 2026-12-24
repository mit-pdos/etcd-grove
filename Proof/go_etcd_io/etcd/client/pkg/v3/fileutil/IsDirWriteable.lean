/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/IsDirWriteable.lean`, over `filepath.Join`/`Abs`,
`os.WriteFile.specEmptySncN` (`.touch` absent: the create, its fraction `r` borrowed from the lender at the step) or
`os.WriteFile.specTruncS` (a leftover file: the `O_TRUNC` write, no name changed), then `os.Remove.specFileSncNFmt`
(the unlink, borrowed again). Each borrowed step's outcome gives the claim back at its history, which `touchOk`
admits: one entry, begun after the claim's last (`crOutN`'s `h.next ≤ s`, `logOut`'s), writing `.touch` only, a file
or nothing there (hNS H7, N2-os item 5 rev. 9).
-/
module

public import Proof.errors.OsErr
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Spec.path.filepath.Join
public import Spec.path.filepath.Abs
public import Spec.os.WriteFileN
public import Spec.os.WriteFileTrunc
public import Spec.os.RemoveN
public import Spec.os.WriteFileNNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableNET
public import Spec.os.WriteFileTruncNE
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteableLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalFs

section pure

/-- The claim's history after the probe's create (`crOutN`'s). -/
private def touchCrH (J : Ino) (h : NamesH) : Option (Nat × Nat × Ino) → NamesH
  | none => h
  | some (x, s, i) => h.log x (crEnt J go!".touch" i s) (<[go!".touch" := Node.file i]> h.cur)

/-- The claim's history after the probe's unlink (`rmFileOutN`'s). -/
private def touchRmH (J : Ino) (N : NameSet) (i : Ino) (h : NamesH) : Option (Nat × Nat) → NamesH
  | none => h
  | some (x, s) => h.log x (rmFileEnt J go!".touch" i s) (restrictN N (GMap.delete go!".touch" h.cur))

private theorem touch_ne {b : GoString} (hb : b ≠ go!".touch") : go!".touch" ≠ b := fun h => hb h.symm

/-- The unlink's names agree with the claim's off `.touch`. -/
private theorem touchRm_agree {N : NameSet} {c : Ents} (hc : restrictN N c = c) (b : GoString)
    (hb : b ≠ go!".touch") : restrictN N (GMap.delete go!".touch" c) !! b = c !! b := by
  by_cases hbN : N.Mem b
  · rw [restrictN_lookup _ _ _ hbN, GMap.lookup_delete_ne _ (touch_ne hb)]
  · rw [restrictN_lookup_not _ _ _ hbN, ← hc, restrictN_lookup_not _ _ _ hbN]

private theorem touchRm_none {N : NameSet} {c : Ents} (hN : N.Mem go!".touch") :
    restrictN N (GMap.delete go!".touch" c) !! go!".touch" = none := by
  rw [restrictN_lookup _ _ _ hN]; exact GMap.lookup_delete _ _

private theorem touchCr_ok (J i : Ino) (h : NamesH) (x s : Nat) (hs : h.next ≤ s) (hsx : s ≤ x) :
    touchOk J h (touchCrH J h (some (x, s, i))) := by
  refine Or.inr ⟨x, crEnt J go!".touch" i s, _, rfl, hs, hsx, ?_, ?_, ?_⟩
  · rintro b (hw | ⟨j0, b0, hw⟩)
    · simp only [crEnt, MetaOp.slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      exact hw.2
    · cases hw
  · intro b hnw
    by_cases hb : b = go!".touch"
    · subst hb
      exact absurd (Or.inl (by simp [crEnt, MetaOp.slots])) hnw
    · rw [GMap.lookup_insert_ne _ _ (touch_ne hb)]
  · intro J'; rw [GMap.lookup_insert]; simp

private theorem touchRm_ok (J i : Ino) (N : NameSet) (h : NamesH) (x s : Nat) (hs : h.next ≤ s) (hsx : s ≤ x)
    (hc : restrictN N h.cur = h.cur) (hN : N.Mem go!".touch") :
    touchOk J h (touchRmH J N i h (some (x, s))) := by
  refine Or.inr ⟨x, rmFileEnt J go!".touch" i s, _, rfl, hs, hsx, ?_, ?_, ?_⟩
  · rintro b (hw | ⟨j0, b0, hw⟩)
    · simp only [rmFileEnt, MetaOp.slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      exact hw.2
    · cases hw
  · intro b hnw
    by_cases hb : b = go!".touch"
    · subst hb
      exact absurd (Or.inl (by simp [rmFileEnt, MetaOp.slots])) hnw
    · exact touchRm_agree hc b hb
  · intro J'; rw [touchRm_none hN]; simp

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions]

/-- **The probe's write** of the empty `dir/.touch`: the create, borrowed, if `.touch` is absent; the `O_TRUNC` write
of a leftover file otherwise. After it, the claim at a history `hJ1` changed only at `.touch`, with the lender's state
and what `.touch` holds; on success a file there. -/
private theorem touch_write (E : GoInterface → IProp GF) [OsErr E]
    (wp_WriteFileN : os.WriteFile.specEmptySncNErr E (GF := GF) (hG := hG))
    (wp_WriteFileT : os.WriteFile.specTruncSErr E (GF := GF) (hG := hG))
    (dir : GoString) (R : Roots) (J : Ino) (dq : DFrac) (N : NameSet) (q r qc : Qp) (hJ : NamesH)
    (Ld : NamesH → IProp GF) (sl : GoSlice) (dqs : DFrac) (hN : N.Mem go!".touch") (hqr : q + r = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R dir dq J ∗
        osCallPerm (callKey R dir) qc ∗ osNames J N (DFrac.own q) hJ ∗ Ld hJ ∗
        osNamesLend J N r (touchOk J) Ld ∗ WalFs.tmpEnt (hJ.cur !! go!".touch") ∗ sl ↦*{dqs} ([] : List w8) }}
      (App (App (App (Val (@! os.WriteFile)) (Val #(child dir go!".touch"))) (Val #sl)) (Val #(W32 384)))
    {{ (err : GoInterface), RET #err; errOrNil E err ∗ osPathS R dir dq J ∗ osCallPerm (callKey R dir) qc ∗
        ∃ hJ1, osNames J N (DFrac.own q) hJ1 ∗ Ld hJ1 ∗ WalFs.tmpEnt (hJ1.cur !! go!".touch") ∗
          ⌜(err = interface.nil → ∃ i, hJ1.cur !! go!".touch" = some (.file i)) ∧
            ∀ b, b ≠ go!".touch" → hJ1.cur !! b = hJ.cur !! b⌝ }} := by
  iintro %Φ ⟨#Hospkg, #Hos, #Hsi, Hp, Hperm, Hn, HLd, #HL, Ht, Hsl⟩ HΦ
  rcases hcur : hJ.cur !! go!".touch" with _ | n
  · -- absent: the create, borrowed
    have hsplit : ∀ o, crOutN (GF := GF) J N go!".touch" hJ (DFrac.own r) o ⊢
        iprop(⌜touchOk J hJ (touchCrH J hJ o)⌝ ∗ osNames J N (DFrac.own r) (touchCrH J hJ o) ∗ emp) := by
      intro o
      rcases o with _ | ⟨x, s, i⟩
      · simp only [crOutN, touchCrH]
        iintro H
        isplitr
        · ipureintro; exact Or.inl rfl
        iframe H
      · simp only [crOutN, touchCrH]
        iintro ⟨%hc, Hlog, H⟩
        unfold osLogged
        icases Hlog with ⟨%hsx, -, -⟩
        isplitr
        · ipureintro; exact touchCr_ok J i hJ x s hc.2 hsx
        iframe H
    iunfold osNamesLend at HL
    ihave Hau := HL $$ %(Option (Nat × Nat × Ino)) %hJ %(crOutN J N go!".touch" hJ (DFrac.own r))
      %(fun _ => iprop(emp)) %(touchCrH J hJ) %hsplit HLd
    wp_apply wp_WriteFileN dir go!".touch" sl dqs (W32 384) R J N dq hJ q r qc
        (fun o => iprop(Ld (touchCrH J hJ o) ∗ emp)) touch_nameOk hN hcur hqr (by decide)
      $$ [Hp Hperm Hn Hau Hsl] as %err ⟨#Hfe, Hp, Hperm, -, %o, %hok, ⟨HLd, -⟩, Hout, Htr⟩
    · iframe; iframe #
    iapply HΦ
    iframe Hfe Hp Hperm
    iexists touchCrH J hJ o
    rcases o with _ | ⟨x, s, i⟩
    · simp only [crOutN, crTr, touchCrH]
      iframe Hout HLd
      rw [hcur]
      isplitl []
      · simp only [WalFs.tmpEnt]; iempintro
      ipureintro
      constructor
      · intro he; exact absurd (hok he) (by simp)
      · intros; trivial
    · simp only [crOutN, crTr, touchCrH]
      icases Hout with ⟨-, -, Hout⟩
      iframe Hout HLd
      have hc' : (hJ.log x (crEnt J go!".touch" i s) (<[go!".touch" := Node.file i]> hJ.cur)).cur !!
          go!".touch" = some (.file i) := by simp [NamesH.log]
      rw [hc']
      isplitl [Htr]
      · simp only [WalFs.tmpEnt]; iexact Htr
      ipureintro
      refine ⟨fun _ => ⟨i, hc'⟩, fun b hb => ?_⟩
      simp only [NamesH.log]
      exact GMap.lookup_insert_ne _ _ (touch_ne hb)
  rcases n with i | J'
  rotate_left
  · simp only [WalFs.tmpEnt]
    icases Ht with ⟨⟩
  -- a leftover file: the `O_TRUNC` write, no name changed
  simp only [WalFs.tmpEnt]
  wp_apply wp_WriteFileT dir go!".touch" sl dqs (W32 384) R J i N dq (DFrac.own q) hJ qc touch_nameOk hN hcur
      (by decide) $$ [Hp Hperm Hn Ht Hsl] as %err ⟨#Hfe, Hp, Hperm, Hn, Ht, -⟩
  · iframe; iframe #
  iapply HΦ
  iframe Hfe Hp Hperm
  iexists hJ
  iframe Hn HLd
  rw [hcur]
  isplitl [Ht]
  · simp only [WalFs.tmpEnt]; iexact Ht
  ipureintro
  constructor
  · intro _; exact ⟨i, rfl⟩
  · intros; trivial

/-- `wp_proof` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofErr (E : GoInterface → IProp GF) [OsErr E]
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileN : os.WriteFile.specEmptySncNErr E (GF := GF) (hG := hG))
    (wp_WriteFileT : os.WriteFile.specTruncSErr E (GF := GF) (hG := hG))
    (wp_Remove : os.Remove.specFileSncNFmt (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specErr E (GF := GF) (hG := hG) := by
  intro dir R J dq N q r qc hJ Ld hlen hN hqr
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, HLd, #HL, Ht⟩
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  icases osPathS_cleanAbs_keep R dir dq J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [dir, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [dir, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child dir go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply touch_write E wp_WriteFileN wp_WriteFileT dir R J dq N q r qc hJ Ld sl (DFrac.own 1) hN hqr
      $$ [Hp Hperm Hn HLd Ht Hsl] as %err ⟨#Hfe, Hp, Hperm, %hJ1, Hn, HLd, Ht, %hw⟩
  · iframe; iframe #
  cases err with
  | ok e =>
    (try wp_auto)
    iapply HΦ
    iframe Hfe Hp Hperm
    iexists hJ1
    iframe Hn HLd Ht
    ipureintro
    constructor
    · intro hc; cases hc
    · exact hw.2
  | nil =>
    obtain ⟨i, hc1⟩ := hw.1 rfl
    wp_auto
    imod osNames_restrictCur R J N _ hJ1 CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hrc⟩
    have hsplit : ∀ o, rmFileOutN (GF := GF) J N go!".touch" i hJ1 (DFrac.own r) o ⊢
        iprop(⌜touchOk J hJ1 (touchRmH J N i hJ1 o)⌝ ∗ osNames J N (DFrac.own r) (touchRmH J N i hJ1 o) ∗
          emp) := by
      intro o
      rcases o with _ | ⟨x, s⟩
      · simp only [rmFileOutN, logOut, claimOut, touchRmH]
        iintro ⟨-, H⟩
        isplitr
        · ipureintro; exact Or.inl rfl
        iframe H
      · simp only [rmFileOutN, logOut, claimOut, touchRmH]
        iintro ⟨⟨%hs, Hlog⟩, H⟩
        unfold osLogged
        icases Hlog with ⟨%hsx, -, -⟩
        isplitr
        · ipureintro; exact touchRm_ok J i N hJ1 x s hs hsx hrc hN
        iframe H
    iunfold osNamesLend at HL
    ihave Hau := HL $$ %(Option (Nat × Nat)) %hJ1 %(rmFileOutN J N go!".touch" i hJ1 (DFrac.own r))
      %(fun _ => iprop(emp)) %(touchRmH J N i hJ1) %hsplit HLd
    wp_apply wp_Remove dir go!".touch" J i N R dq hJ1 q r qc (fun o => iprop(Ld (touchRmH J N i hJ1 o) ∗ emp))
        touch_nameOk hN hc1 hqr $$ [Hp Hperm Hn Hau]
      as %e ⟨-, Hp, Hperm, ⟨%o, %hoc, ⟨HLd, -⟩, Hout⟩, #Hsh⟩
    · iframe; iframe #
    ihave #Hre : errOrNil E e $$ []
    · icases Hsh with (%h0 | ⟨%en, %hen, #Hpe⟩)
      · subst h0; iapply errOrNil_nil
      · iapply (errnoPathErr_osErrOrNil E e en hen) $$ Hsys Hpe
    (try wp_auto)
    iapply HΦ
    iframe Hre Hp Hperm
    iexists touchRmH J N i hJ1 o
    rcases o with _ | ⟨x, s⟩
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      icases Hout with ⟨-, Hout⟩
      iframe Hout HLd Ht
      ipureintro
      exact ⟨fun he => absurd (hoc.1 he) (by simp), hw.2⟩
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      icases Hout with ⟨-, Hout⟩
      iframe Hout HLd
      have hc' : (hJ1.log x (rmFileEnt J go!".touch" i s)
          (restrictN N (GMap.delete go!".touch" hJ1.cur))).cur !! go!".touch" = none := by
        simp only [NamesH.log]; exact touchRm_none hN
      rw [hc']
      isplitl []
      · simp only [WalFs.tmpEnt]; iempintro
      ipureintro
      refine ⟨fun _ => hc', fun b hb => ?_⟩
      simp only [NamesH.log]
      rw [touchRm_agree hrc b hb]
      exact hw.2 b hb

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proof
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileN : os.WriteFile.specEmptySncN (GF := GF) (hG := hG))
    (wp_WriteFileT : os.WriteFile.specTruncS (GF := GF) (hG := hG))
    (wp_Remove : os.Remove.specFileSncNFmt (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF) (hG := hG) :=
  go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofErr (fmtErrorOk (GF := GF) (hG := hG)) wp_Join wp_Abs wp_WriteFileN wp_WriteFileT wp_Remove

/-- **`IsDirWriteable` with no error** (`Spec/.../IsDirWriteableNE.lean`): `wp_proof`'s create branch, the create
and the unlink each answering `nil`. -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofNE
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileNE : os.WriteFile.specEmptySncNNE (GF := GF) (hG := hG))
    (wp_Remove : os.Remove.specFileSncNFmt (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNE (GF := GF) (hG := hG) := by
  intro dir R J dq N q r qc hJ Ld hlen hN hqr hcur hNE hfit
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, HLd, #HL⟩
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  icases osPathS_cleanAbs_keep R dir dq J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [dir, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [dir, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child dir go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  -- the create, borrowed
  have hsplit : ∀ o, crOutN (GF := GF) J N go!".touch" hJ (DFrac.own r) o ⊢
      iprop(⌜touchOk J hJ (touchCrH J hJ o)⌝ ∗ osNames J N (DFrac.own r) (touchCrH J hJ o) ∗ emp) := by
    intro o
    rcases o with _ | ⟨x, s, i⟩
    · simp only [crOutN, touchCrH]
      iintro H
      isplitr
      · ipureintro; exact Or.inl rfl
      iframe H
    · simp only [crOutN, touchCrH]
      iintro ⟨%hc, Hlog, H⟩
      unfold osLogged
      icases Hlog with ⟨%hsx, -, -⟩
      isplitr
      · ipureintro; exact touchCr_ok J i hJ x s hc.2 hsx
      iframe H
  ihave #HL' := HL
  iunfold osNamesLend at HL'
  ihave Hau := HL' $$ %(Option (Nat × Nat × Ino)) %hJ %(crOutN J N go!".touch" hJ (DFrac.own r))
    %(fun _ => iprop(emp)) %(touchCrH J hJ) %hsplit HLd
  wp_apply wp_WriteFileNE dir go!".touch" sl (DFrac.own 1) (W32 384) R J N dq hJ q r qc
      (fun o => iprop(Ld (touchCrH J hJ o) ∗ emp)) touch_nameOk hN hcur hqr (by decide) hNE hfit
    $$ [Hp Hperm Hn Hau Hsl] as ⟨Hp, Hperm, -, %o, %hok, ⟨HLd, -⟩, Hout, -⟩
  · iframe; iframe #
  obtain ⟨⟨x, s, i⟩, rfl⟩ := Option.isSome_iff_exists.1 hok
  simp only [crOutN, touchCrH]
  icases Hout with ⟨-, -, Hn⟩
  generalize hh1 : hJ.log x (crEnt J go!".touch" i s) (<[go!".touch" := Node.file i]> hJ.cur) = hJ1
  have hc1 : hJ1.cur !! go!".touch" = some (.file i) := by subst hh1; simp [NamesH.log]
  have hw2 : ∀ b, b ≠ go!".touch" → hJ1.cur !! b = hJ.cur !! b := by
    intro b hb; subst hh1; simp only [NamesH.log]; exact GMap.lookup_insert_ne _ _ (touch_ne hb)
  (try wp_auto)
  imod osNames_restrictCur R J N _ hJ1 CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hrc⟩
  have hsplit2 : ∀ o, rmFileOutN (GF := GF) J N go!".touch" i hJ1 (DFrac.own r) o ⊢
      iprop(⌜touchOk J hJ1 (touchRmH J N i hJ1 o)⌝ ∗ osNames J N (DFrac.own r) (touchRmH J N i hJ1 o) ∗
        emp) := by
    intro o
    rcases o with _ | ⟨x, s⟩
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      iintro ⟨-, H⟩
      isplitr
      · ipureintro; exact Or.inl rfl
      iframe H
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      iintro ⟨⟨%hs, Hlog⟩, H⟩
      unfold osLogged
      icases Hlog with ⟨%hsx, -, -⟩
      isplitr
      · ipureintro; exact touchRm_ok J i N hJ1 x s hs hsx hrc hN
      iframe H
  iunfold osNamesLend at HL
  ihave Hau := HL $$ %(Option (Nat × Nat)) %hJ1 %(rmFileOutN J N go!".touch" i hJ1 (DFrac.own r))
    %(fun _ => iprop(emp)) %(touchRmH J N i hJ1) %hsplit2 HLd
  wp_apply wp_Remove dir go!".touch" J i N R dq hJ1 q r qc (fun o => iprop(Ld (touchRmH J N i hJ1 o) ∗ emp))
      touch_nameOk hN hc1 hqr $$ [Hp Hperm Hn Hau]
    as %e ⟨-, Hp, Hperm, ⟨%o, %hoc, ⟨HLd, -⟩, Hout⟩, -⟩
  · iframe; iframe #
  have he : e = interface.nil := hoc.2 ⟨hNE.on, hfit⟩
  subst he
  obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (hoc.1 rfl)
  (try wp_auto)
  iapply HΦ
  iframe Hp Hperm
  iexists touchRmH J N i hJ1 (some (x, s))
  simp only [rmFileOutN, logOut, claimOut, touchRmH]
  icases Hout with ⟨-, Hout⟩
  iframe Hout HLd
  ipureintro
  refine ⟨touchRm_none hN, fun b hb => ?_⟩
  simp only [NamesH.log]
  rw [touchRm_agree hrc b hb]
  exact hw2 b hb

/-- **`IsDirWriteable` with no error over a leftover `.touch`** (`Spec/.../IsDirWriteableNET.lean`): `.touch` absent is
`wp_proofNE`; a leftover file is truncated by the probe's write (`os.WriteFile.specTruncSNE`: no name changes), then
unlinked as in `wp_proofNE`. -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofNET
    (wp_Join : filepath.Join.spec (GF := GF) (hG := hG))
    (wp_Abs : filepath.Abs.spec (GF := GF) (hG := hG))
    (wp_WriteFileNE : os.WriteFile.specEmptySncNNE (GF := GF) (hG := hG))
    (wp_WriteFileTNE : os.WriteFile.specTruncSNE (GF := GF) (hG := hG))
    (wp_Remove : os.Remove.specFileSncNFmt (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.specNET (GF := GF) (hG := hG) := by
  intro dir R J dq N q r qc hJ Ld hlen hN hqr hNE hfit
  rcases hcur : hJ.cur !! go!".touch" with _ | n
  · -- absent: `wp_proofNE`
    iintro %Φ ⟨#Hpkg, #Hinv, #Hsi, Hp, Hperm, Hn, HLd, #HL, -⟩ HΦ
    iapply (go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.wp_proofNE wp_Join wp_Abs wp_WriteFileNE wp_Remove
      dir R J dq N q r qc hJ Ld hlen hN hqr hcur hNE hfit) $$ [Hp Hperm Hn HLd] HΦ
    iframe; iframe #
  rcases n with i | J'
  rotate_left
  · iintro %Φ ⟨-, -, -, -, -, -, -, -, Ht⟩ -
    simp only [WalFs.tmpEnt]
    icases Ht with ⟨⟩
  -- a leftover file: the `O_TRUNC` write (no name changed), then the unlink
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hn, HLd, #HL, Ht⟩
  simp only [WalFs.tmpEnt]
  ihave #Hospkg : isPkgInit (PROP := IProp GF) pkg_id.os $$ []
  · iPkgInit
  icases osPathS_cleanAbs_keep R dir dq J $$ Hp with ⟨Hp, %hclean⟩
  (try wp_auto)
  wp_apply wp_slice_literal (V := GoString) [dir, go!".touch"]
  isplitr
  · ipureintro; rfl
  iintro %jsl ⟨Hjsl, -⟩
  (try wp_auto)
  wp_apply wp_Join _ [dir, go!".touch"] _ (by simp [_root_.Perennial.strings.joinMax]; omega) $$ [$Hjsl] as %pth ⟨%hpth, -⟩
  rw [join_child hclean touch_nameOk] at hpth
  subst hpth
  (try wp_auto)
  wp_apply wp_Abs (child dir go!".touch") (child_head hclean)
  rw [abs_child hclean touch_nameOk]
  (try wp_auto)
  wp_apply wp_string_to_bytes ([] : GoString) as %sl ⟨Hsl, -⟩
  (try wp_auto)
  wp_apply wp_WriteFileTNE dir go!".touch" sl (DFrac.own 1) (W32 384) R J i N dq (DFrac.own q) hJ qc touch_nameOk hN
      hcur (by decide) hNE hfit $$ [Hp Hperm Hn Ht Hsl] as ⟨Hp, Hperm, Hn, -, -⟩
  · iframe; iframe #
  (try wp_auto)
  imod osNames_restrictCur R J N _ hJ CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, %hrc⟩
  have hsplit2 : ∀ o, rmFileOutN (GF := GF) J N go!".touch" i hJ (DFrac.own r) o ⊢
      iprop(⌜touchOk J hJ (touchRmH J N i hJ o)⌝ ∗ osNames J N (DFrac.own r) (touchRmH J N i hJ o) ∗
        emp) := by
    intro o
    rcases o with _ | ⟨x, s⟩
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      iintro ⟨-, H⟩
      isplitr
      · ipureintro; exact Or.inl rfl
      iframe H
    · simp only [rmFileOutN, logOut, claimOut, touchRmH]
      iintro ⟨⟨%hs, Hlog⟩, H⟩
      unfold osLogged
      icases Hlog with ⟨%hsx, -, -⟩
      isplitr
      · ipureintro; exact touchRm_ok J i N hJ x s hs hsx hrc hN
      iframe H
  iunfold osNamesLend at HL
  ihave Hau := HL $$ %(Option (Nat × Nat)) %hJ %(rmFileOutN J N go!".touch" i hJ (DFrac.own r))
    %(fun _ => iprop(emp)) %(touchRmH J N i hJ) %hsplit2 HLd
  wp_apply wp_Remove dir go!".touch" J i N R dq hJ q r qc (fun o => iprop(Ld (touchRmH J N i hJ o) ∗ emp))
      touch_nameOk hN hcur hqr $$ [Hp Hperm Hn Hau]
    as %e ⟨-, Hp, Hperm, ⟨%o, %hoc, ⟨HLd, -⟩, Hout⟩, -⟩
  · iframe; iframe #
  have he : e = interface.nil := hoc.2 ⟨hNE.on, hfit⟩
  subst he
  obtain ⟨⟨x, s⟩, rfl⟩ := Option.isSome_iff_exists.1 (hoc.1 rfl)
  (try wp_auto)
  iapply HΦ
  iframe Hp Hperm
  iexists touchRmH J N i hJ (some (x, s))
  simp only [rmFileOutN, logOut, claimOut, touchRmH]
  icases Hout with ⟨-, Hout⟩
  iframe Hout HLd
  ipureintro
  exact ⟨touchRm_none hN, fun b hb => touchRm_agree hrc b hb⟩

end proof

end EtcdGrove
end Perennial
