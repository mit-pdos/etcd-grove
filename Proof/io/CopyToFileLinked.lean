/- SaveWithVersion copies from the client reader into the new .part file.
The destination implements ReaderFrom, so the generic loop runs only after
the file and socket optimizations have declined this source. -/
module

public import Proof.io.CopyFiles
public import Proof.io.CopyStreamLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [os.Assumptions]

/-- A plain reader reaches genericReadFrom without changing the file. -/
theorem os.File.ReadFrom.wp_proofStream (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd)
    (ri : GoInterfaceOk) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (hE : ∀ bs e, E bs e ⊢ fmtErrorOkOrNil e)
    (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true)
    (hwt : go.typeSetContains ri.ty _root_.Perennial.io.WriterTo.ty = false)
    (hlr : ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty)
    (hsc : go.typeSetContains ri.ty _root_.Perennial.syscall.Conn.ty = false) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownOff bf (W64 0) ∗ io.copyDst dd.ino (· = []) ∗ io.readerStream ri S E ∗ S [] }}
    (App (Val (bf @!! go.GoType.PointerType os.File.ty @!! go!"ReadFrom")) (Val #(GoInterface.ok ri)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      io.streamCopied bf dd.ino S E n err }} := by
  obtain ⟨ty, v⟩ := ri
  change go.typeSetContains ty _root_.Perennial.syscall.Conn.ty = false at hsc
  change ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty at hlr
  have hfile : ty ≠ go.GoType.PointerType os.File.ty := by
    intro he
    subst ty
    have ht : go.typeSetContains (go.GoType.PointerType os.File.ty)
        _root_.Perennial.syscall.Conn.ty = true := by go_type_set
    rw [ht] at hsc
    cases hsc
  have hfwt : ty ≠ os.fileWithoutWriteTo.ty := by
    intro he
    subst ty
    have ht : go.typeSetContains os.fileWithoutWriteTo.ty
        _root_.Perennial.syscall.Conn.ty = true := by go_type_set
    rw [ht] at hsc
    cases hsc
  wp_start as ⟨#Hinv, #Hos, Hbf, Hfdd, Ho, Hd, #Hr, HS⟩
  iunfold os.ownFile at Hbf
  icases Hbf with ⟨%ind, #Hbfp, Hdfd, #Hdn, #Hdnb, #Hdap, #Hdsys⟩
  ihave %hbfn := typedPointsto_not_null bf _ _ $$ Hbfp
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  rw [decide_eq_false hbfn]
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  ihave #Hbf3 := Hbfp
  iStructNamed Hbf3
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  (try rw [show (go!"os.tryLimitedReader" : GoString) = os.tryLimitedReader from rfl])
  wp_func_call
  wp_call
  try wp_auto
  simp only [hlr, ↓reduceIte, _root_.decide_false]
  wp_auto
  simp only [hfile, ↓reduceIte, _root_.decide_false]
  wp_auto
  simp only [hfwt, ↓reduceIte, _root_.decide_false]
  wp_auto
  wp_method_call
  wp_call
  try wp_auto
  (try rw [show (go!"os.tryLimitedReader" : GoString) = os.tryLimitedReader from rfl])
  wp_func_call
  wp_call
  try wp_auto
  simp only [hlr, ↓reduceIte, _root_.decide_false]
  wp_auto
  (try rw [show (go!"os.getPollFDAndNetwork" : GoString) = os.getPollFDAndNetwork from rfl])
  wp_func_call
  wp_call
  try wp_auto
  simp only [hsc]
  try wp_auto
  (try simp only [show (!(zero_val Bool) : Bool) = true from rfl])
  try wp_auto
  wp_func_call
  wp_call
  try wp_auto
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  wp_apply (io.wp_copyGenericStream bf fdd nd dd ⟨ty, v⟩ S E hE hfdd hwr hwt hlr)
    $$ [Hdfd Hfdd Ho Hd HS] as %n %err Hres
  · iunfold os.ownFile
    iframe; iframe #
  iapply HΦ
  iexact Hres

/-- Copy from a stream such as *snapshotReadCloser to a truncated file.
On success the file contents are exactly the bytes at the reader's EOF. -/
theorem io.Copy.wp_proofToFile [go.BasicIntoValInj]
    (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd)
    (ri : GoInterfaceOk) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (hE : ∀ bs e, E bs e ⊢ fmtErrorOkOrNil e)
    (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true)
    (hwt : go.typeSetContains ri.ty _root_.Perennial.io.WriterTo.ty = false)
    (hlr : ri.ty ≠ go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty)
    (hsc : go.typeSetContains ri.ty _root_.Perennial.syscall.Conn.ty = false) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownOff bf (W64 0) ∗ trFile dd.ino True ∗ io.readerStream ri S E ∗ S [] }}
    (App (App (Val (@! _root_.Perennial.io.Copy))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #bf))) (Val #(GoInterface.ok ri)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      io.streamCopied bf dd.ino S E n err }} := by
  obtain ⟨ty, v⟩ := ri
  change go.typeSetContains ty _root_.Perennial.io.WriterTo.ty = false at hwt
  wp_start as ⟨#Hinv, #Hos, Hbf, Hfdd, Ho, Htr, #Hr, HS⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  simp only [hwt]
  wp_auto
  have hrf : go.typeSetContains (go.GoType.PointerType os.File.ty)
      _root_.Perennial.io.ReaderFrom.ty = true := by go_type_set
  simp only [hrf, ↓reduceIte]
  wp_auto
  ihave Hd := io.trFile_copyDst dd.ino $$ Htr
  wp_apply (os.File.ReadFrom.wp_proofStream bf fdd nd dd ⟨ty, v⟩ S E hE hfdd hwr hwt hlr hsc)
    $$ [$Hinv $Hos $Hbf $Hfdd $Ho $Hd $Hr $HS] as %n %err Hres
  iapply HΦ
  iexact Hres

end Perennial.EtcdGrove
