/- Appending a buffer to the temporary file in SaveWithVersion. -/
module

public import Proof.io.CopyGeneric
public import Proof.io.ReaderStream

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Limit the next Read using the current file size, even when the source
stream's declared maximum exceeds the largest file. -/
theorem io.wp_copyDst_size (e : Expr) (Φ : val → IProp GF) (h : toVal e = none) (i : Ino)
    (bs : List w8) :
    ⊢ io.copyDst i (· = bs) -∗
      (⌜bs.length ≤ maxBytes⌝ -∗ io.copyDst i (· = bs) -∗ WP e {{ Φ }}) -∗ WP e {{ Φ }} := by
  iintro Hd Hk
  ihave ⟨%m, %xs, Hm, Hb, %hx⟩ := io.copyDst_elim i _ $$ Hd
  obtain ⟨hok, hl, he⟩ := hx
  iapply Fs.wp_osMeta_size _ _ h i _ m $$ Hm
  iintro %hmax Hm
  have hs : bs.length ≤ maxBytes := by rw [← he, List.length_map, hl]; exact hmax
  iapply Hk $$ %hs
  iapply io.copyDst_intro i _ m xs hok hl he
  iframe

variable [os.Assumptions]

/-- Each nonempty Write at the current end appends the whole chunk on success.
A failed write may have modified the file even for a reported count of zero. -/
theorem os.File.Write.wp_part (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd)
    (sl : GoSlice) (xs bs : List w8) (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true)
    (hn : 0 < xs.length) (hl : xs.length ≤ 32768) :
    {{ osInv (GF := GF) ∗ os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
       os.ownOff bf (W64 bs.length) ∗ sl ↦* xs ∗ io.copyDst dd.ino (· = bs) }}
      (App (Val (bf @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
       os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗ sl ↦* xs ∗
       ((⌜err = interface.nil ∧ n = W64 xs.length⌝ ∗ os.ownOff bf (W64 (bs ++ xs).length) ∗
         io.copyDst dd.ino (· = bs ++ xs)) ∨
        (⌜err ≠ interface.nil⌝ ∗ fmtErrorOkOrNil err ∗ ∃ o, os.ownOff bf o ∗ trFile dd.ino False)) }} := by
  iintro %Φ ⟨#Hinv, Hbf, Hfd, Ho, Hsl, Hd⟩ HΦ
  ihave ⟨%md, %xsd, Hdm, Hdb, Hde, Hmc, %hd⟩ := io.copyDst_open dd.ino _ xs.length $$ Hd
  obtain ⟨hok, hxl, hxv, hms⟩ := hd
  iapply Fs.wp_osMeta_size _ _ rfl dd.ino _ md $$ Hdm
  iintro %hmax Hdm
  unfold maxBytes at hmax
  have hjN := (os.cfr_natZ bs.length (by omega)).2
  have hjI := os.cfr_natInt bs.length (by omega)
  have hW := os.File.Write.wp_long (GF := GF) (hG := hG) bf fdd nd (DFrac.own 1)
    sl xs (DFrac.own 1) (W64 bs.length) (DFrac.own 1) dd md [] hfdd hwr (by omega)
    (by rw [hjN]; omega) hok.2.2.1 hn (by rw [hjN, hms]; simp) (by rw [hjI]; omega)
  rw [hjN] at hW
  wp_apply hW $$ [$Hinv $Hbf $Ho $Hsl $Hfd $Hdm $Hde $Hmc]
    as %n %err ⟨Hbf, Hsl, Hfd, -, Hwr, #Herr⟩
  iapply HΦ
  iframe Hbf Hfd Hsl
  icases Hwr with (⟨%ys, %hs, Hdm, Hys, Ho⟩ | ⟨%k, %A, %E, %ys, %hs, Hdm, Hys, Ho⟩)
  · ileft
    obtain ⟨rfl, rfl, hpw⟩ := hs
    rw [List.length_append, os.cfr_W64_add]
    iframe Ho
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    have hcw := io.copyDst_wrote (GF := GF) dd.ino md (pwPost md bs.length xs.length xs.length)
      bs.length xsd ys xs xs.length xs.length hms hok hxl (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl)
      hpw.1 (fun i hi => (hpw.2 i hi).1)
    rw [hxv, List.take_length] at hcw
    iapply hcw
    iframe
  · iright
    obtain ⟨he, hkA, hAx, -, -, hpw, -, -⟩ := hs
    iframe %he Herr
    iexists _
    iframe Ho
    have hcw := io.copyDst_wrote (GF := GF) dd.ino md (os.pwPostE md bs.length A k E)
      bs.length xsd ys xs A k hms hok hxl hkA (by omega) (Or.inr ⟨E, rfl⟩)
      hpw.1 (fun i hi => (hpw.2 i hi).1)
    iapply io.copyDst_trFile dd.ino (· = xsd.map Prod.fst ++ xs.take k)
    iapply hcw
    iframe

end Perennial.EtcdGrove
