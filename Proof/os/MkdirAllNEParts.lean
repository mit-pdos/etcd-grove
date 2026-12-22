/- Lean-first (no Rocq counterpart).

What `os.MkdirAll`'s no-error spec (`Spec/os/MkdirAllNE.lean`) needs of its own model's code, a defs module:
`modelMode(ty)` keeps the type bits `ty` (`os.wp_modelModeKeeps`); `os.Stat` of a directory, an error only
where the file system can fail on the path, and on success a `fileStat` whose mode has `ModeDir`
(`os.Stat.wp_proofDirSWm`, `StatNE.lean`'s `wp_proofDirSW` with the mode kept); and so `os.MkdirAll` of an existing
directory returns `nil` where the file system cannot fail on it (`os.MkdirAll.wp_proofDirNE`: its first `Stat`
succeeds, `IsDir` holds).
-/
module

public import Proof.os.StatNE
public import Proof.os.MkdirAllParts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- `modelMode(ty)` returns a `FileMode` with every bit of `ty`. -/
theorem os.wp_modelModeKeeps (ty : w32) (Φ : val → IProp GF) :
    (∀ m : w32, ⌜m &&& ty = ty⌝ -∗ Φ #m) ⊢ WP (App (Val (@! os.modelMode)) (Val #ty)) {{ Φ }} := by
  iintro HΦ
  wp_func_call; wp_call
  try wp_auto
  wp_apply internal.gomodel.wp_ChooseUint64 as %x -
  try wp_auto
  iapply HΦ
  ipureintro
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]; cases BitVec.getLsbD ty i <;> simp

/-- `os.ownFileStat` without the mode (the mode is `os.fileStatDir`'s, or unknown). -/
def os.ownFileStatM (fs : Loc) (sz : w64) : IProp GF :=
  iprop(structFieldRef os.fileStat go!"size" fs ↦□ sz ∗
    ∃ name : GoString, structFieldRef os.fileStat go!"name" fs ↦□ name)

/-- The `fileStat` at `fs` has a mode with `ModeDir` (`1 << 31`). -/
def os.fileStatDir (fs : Loc) : IProp GF :=
  iprop(∃ mode : w32, structFieldRef os.fileStat go!"mode" fs ↦□ mode ∗
    ⌜mode &&& W32 2147483648 = W32 2147483648⌝)

/-- `wp_stat_dirSW` with the mode kept: a directory's has `ModeDir`. -/
theorem os.model.wp_stat_dirSWm (op p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (App (Val (@! os.modelStat)) (Val #op)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc ∗
        ((∃ (fs : Loc) (sz : w64), ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStatM fs sz ∗ os.fileStatDir fs) ∨
         ⌜err ≠ interface.nil ∧ ¬ FsNoErrAt p⌝) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm⟩
  imod osLogLb_0 with #Hlb
  icases osPathS_pathIn_keep R p dq J $$ Hp with ⟨%hpin, Hp⟩
  try wp_auto
  wp_stub os.fsPathKind.impl
  wp_apply wp_osPathKindS R p hpin.2 CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi
    as %k %hk
  have hk2 : k ≠ W64 2 := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  try wp_auto
  try rw [decide_eq_false hk2]
  try wp_auto
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HΦ
  wp_for_step
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  rw [show W64 0x80000 = flRO from rfl]
  -- PORT: which stub? (OpenDirSW)
  wp_apply wp_osOpenDirSW R p J dq t s0 qc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hk as %fd %e %hres %hw Hperm Hp Hfd
  by_cases he4 : e = W64 4
  · iclear Hfd
    rw [decide_eq_true he4]
    try wp_auto
    try rw [os.fileStat_ty_eq]
    wp_for_post
    inext
    iapply IH $$ Hperm Hp HΦ [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  by_cases he0 : e = W64 0
  · subst he0
    ihave Hfd := Hfd $$ %rfl
    rw [decide_eq_true rfl]
    try wp_auto
    try wp_auto
    wp_stub os.fsFdKind.impl
    wp_apply wp_osFdKindDirS fd J .idle CoPset.subseteq_top $$ Hos Hfd as Hfd
    wp_apply internal.gomodel.wp_ChooseUint64 as %sz -
    iapply wp_fupd
    try wp_auto
    wp_stub os.fsDirClose.impl
    wp_apply wp_osDirCloseS fd J .idle CoPset.subseteq_top $$ Hos Hfd as %e2
    iStructNamed «$r0»
    try wp_auto
    wp_apply filepathlite.Base.wp_proofLex as %nm _
    try wp_auto
    wp_apply os.wp_modelModeKeeps as %x %hx
    ipersist name
    ipersist size
    ipersist mode
    imodintro
    wp_for_post
    iapply HΦ
    iframe
    ileft
    iexists «$r0_ptr», _
    unfold os.ownFileStatM os.fileStatDir
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []
    · isplitl []
      · iassumption
      iexists _; iassumption
    iexists _
    isplitr
    · iassumption
    ipureintro; exact hx
  · iclear Hfd
    rw [decide_eq_false he0]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.modelPathError.wp_proof
    iintro %pe
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    iright
    ipureintro
    refine ⟨(fun hc => by cases hc), fun hne => ?_⟩
    rcases hw hne with h0 | h4
    · exact he0 h0
    · exact he4 h4

/-- `os.Stat(p)` of the directory `J`, an error only when the file system can fail on `p`, and on
success a mode with `ModeDir`. -/
theorem os.Stat.wp_proofDirSWm (p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Stat)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc ∗
        ((∃ (fs : Loc) (sz : w64), ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStatM fs sz ∗ os.fileStatDir fs) ∨
         ⌜err ≠ interface.nil ∧ ¬ FsNoErrAt p⌝) }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.wp_stat_dirSWm $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- **`os.MkdirAll(p)` of the existing directory `J`**, where the file system cannot fail on `p`:
`nil`, nothing changed (its `Stat` succeeds with `ModeDir`, so it returns at once). -/
theorem os.MkdirAll.wp_proofDirNE (p : GoString) (perm : w32) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp)
    (hne : FsNoErrAt p) :
    {{ syscall.errnoOk (GF := GF) ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗
        osCallPerm (callKey R p) qc }}
      (App (App (Val (@! os.MkdirAll)) (Val #p)) (Val #perm))
    {{ RET #interface.nil; osPathS R p dq J ∗ osCallPerm (callKey R p) qc }} := by
  wp_start as ⟨#Hsys, #Hos, #Hsi, Hp, Hperm⟩
  try wp_auto
  wp_apply os.Stat.wp_proofDirSWm p R J dq qc $$ [Hp Hperm] as %fi %err ⟨Hp, Hperm, Hres⟩
  · iframe; iframe #
  icases Hres with (⟨%fs, %sz, %hfe, Hfs, Hd⟩ | %herr)
  · obtain ⟨rfl, rfl⟩ := hfe
    try wp_auto
    unfold os.ownFileStatM os.fileStatDir
    icases Hfs with ⟨#Hsz, -⟩
    icases Hd with ⟨%mode, #Hmode, %hmode⟩
    wp_method_call
    wp_call
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    haveI : go.NotInterface go.uint32 := ⟨trivial⟩
    try wp_auto
    wp_method_call
    wp_call
    try wp_auto
    wp_if_destruct
    · rw [hmode] at Hif; exact absurd Hif (by decide)
    · try wp_auto
      iapply HΦ
      iframe
  · exact absurd herr.2 (fun h => h hne)

end proof

end EtcdGrove
end Perennial
