/- The explicit file Close in SaveWithVersion and the later deferred Close. -/
module

public import Proof.os.File__Close
public import Proof.os.Off
public import Proof.errors.PathErrnoTree
public import Proof.errors.NewVar
public import Spec.fmt.ErrorfWraps
public import Perennial.Proof.errors.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs
open _root_.Perennial.errors (TreeTyped comparableTarget_pointer errorWalkNode IsWalk isWalk_det)

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- Close the unlocked file from `wp_open_part`. Even on failure the fd has
been consumed and the File now holds -1. The offset is unchanged. -/
theorem wp_close_part [os.Assumptions] (f : Loc) (fd : w64) (name : GoString) (i : Ino) (off : w64) :
    {{ osInv (GF := GF) ∗ os.ownFile f fd name (.own 1) ∗
        osFd fd (.own 1) ⟨i, false, true, none, none⟩ ∗ os.ownOff f off }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err;
        os.ownFile f (-1 : w64) name (.own 1) ∗ os.ownOff f off ∗
        ⌜err = interface.nil ∨ ¬ FsNoErr⌝ ∗ fmtErrorOkOrNil err }} := by
  iintro %Φ ⟨#Hinv, Hf, Hfd, Hoff⟩ HΦ
  wp_apply os.File.Close.wp_proof f fd name ⟨i, false, true, none, none⟩
    $$ [$Hinv $Hf $Hfd] as %e ⟨Hf, %he, Herr⟩
  · iapply lockToks_unlocked <;> rfl
  iapply HΦ
  iframe Hf Hoff Herr
  ipureintro; exact he

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
private theorem closed_target :
    isPkgInit (PROP := IProp GF) pkg_id.os ⊢ ∃ x : Loc,
      fmtErrorOk (esErr x) ∗ typedPointsto (globalAddr os.ErrClosed) (esErr x) DFrac.discard := by
  refine (isPkgInit_access (PROP := IProp GF) pkg_id.os).trans ?_
  dsimp only [isPkgInitDef, os.os_is_pkg_init_inst]
  iintro ⟨-, -, -, -, He, -, -⟩
  iexact He

variable [os.Assumptions] [_root_.Perennial.errors.Assumptions]

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- The PathError returned by the second close unwraps to its target. -/
private theorem pathError_is_closed (pe x : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.errors ⊢
      structFieldRef io.fs.PathError go!"Err" pe ↦□ esErr x -∗
      errIsYes (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe) (esErr x) := by
  iintro #Hi #Hc
  obtain ⟨hIsP, hUP⟩ := pathError_methods (GF := GF) (hG := hG)
  obtain ⟨hp, ⟨-, hU1, hU2⟩, hIs⟩ := errorString_leaf x
  let err := interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe
  let S : GoError → Prop := fun e => e = err ∨ e = esErr x
  let I : GoInterfaceOk → Bool → Prop := fun _ b => b = false
  let U : GoInterfaceOk → List GoError → Prop :=
    fun ii cs => cs = if interface.ok ii = err then [esErr x] else []
  have hne : err ≠ esErr x := pathError_ne_es pe x
  have htyped : TreeTyped S (esErr x) := by
    intro ii tii hii _ _
    rcases hii with h | h
    · unfold err at h; cases h; exact ⟨pe, rfl⟩
    · cases h; exact ⟨x, rfl⟩
  have hc := comparableTarget_pointer (GF := GF) (hG := hG) S (esErr x)
    (fun tii h => by cases h; exact hp) htyped
  unfold errIsYes
  iintro !> %Φ !> - HΦ
  wp_apply +noauto _root_.Perennial.errors.wp_Is S I U err (esErr x) hc
    $$ [$Hi] as %b ⟨-, %HW⟩
  · isplitl
    · iintro !> %ii %hii
      rcases hii with h | h
      · unfold err at h; cases h
        unfold errorWalkNode
        simp only [hIsP, hUP, reduceCtorEq, ↓reduceIte]
        isplitr
        · ipureintro; rfl
        iintro !> %Ψ - HΨ
        wp_apply wp_pathError_Unwrap pe (esErr x) $$ [$Hc]
        iapply HΨ
        ipureintro
        exact ⟨Or.inr rfl, (ite_eq_left rfl).symm⟩
      · cases h
        unfold errorWalkNode
        simp only [hIs, hU1, hU2, ↓reduceIte]
        isplitr
        · ipureintro; rfl
        · ipureintro; exact (ite_eq_right (Ne.symm hne)).symm
    · ipureintro; exact Or.inl rfl
  have hW := HW (by unfold err; intro h; cases h) (by intro h; cases h)
  have hyes : IsWalk true I U (esErr x) err true := by
    exact .hit (cs := [esErr x]) (fun _ => hne) rfl (ite_eq_left rfl).symm (.eq rfl rfl)
  have hb := isWalk_det (fun _ _ _ h h' => h.trans h'.symm)
    (fun _ _ _ h h' => h.trans h'.symm) hW hyes
  subst b
  iapply HΦ
  itrivial

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- In the deferred Close, the nonnil error makes the right operand of
`err != nil && !errors.Is(err, os.ErrClosed)` run and evaluate to false. -/
theorem wp_close_part_again (f : Loc) (name : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗
        os.ownFile f (-1 : w64) name (.own 1) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err;
        os.ownFile f (-1 : w64) name (.own 1) ∗ ⌜err ≠ interface.nil⌝ ∗ fmtErrorOk err ∗
          ∃ t : GoInterface, typedPointsto (globalAddr os.ErrClosed) t DFrac.discard ∗ errIsYes err t }} := by
  unfold os.ownFile
  wp_start as ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave ⟨%x, #Heok, #He⟩ := closed_target $$ Hpkg
  unfold os.ErrClosed at *
  ihave #Hf2 := Hf
  iStructNamed Hf2
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hf
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  wp_apply os.modelPathError.wp_proofFields
  iintro %pe #Op #Path #Err
  try wp_auto
  iapply HΦ
  isplitl [Hfd]
  · iexists inner
    iframe
    (repeat' isplitl []) <;> iassumption
  isplitr
  · ipureintro; intro h; cases h
  isplitr
  · iapply os.pathError_fmtErrorOk pe _ _ (esErr x) $$ Op Path Err Heok
  iexists esErr x
  iframe He
  iapply pathError_is_closed pe x $$ Herr Err

end Perennial.EtcdGrove.backend.SnapshotPipe
