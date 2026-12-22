/-
`os.Stat` and `os.Lstat` (the draft model `TrustedCode/os.lean`'s `model.stat`: an `open(O_RDONLY)`,
`FdKind`, an `fstat` of a file, the fd closed) in the tree's shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`), for the WAL's uses (`fileutil.Exist`, `CheckDirPermission`,
`TouchDirAll`, `os.MkdirAll`): of a directory (a spine to it), of a name holding nothing (a fraction
of a claim on it), and of a regular file (a fraction of a claim on its name and of its `OsMeta`, for
the `fstat`: its size). Plain triples (no claim changes); each attempt a `CallBegin` with a fraction
`qc` of the call permission, which comes back. Each is proved once for `model.stat` with any `Op`
(`os.model.wp_stat_*`), then for `Stat` and `Lstat`. A directory's `fileStat` is only
`ownFileStat` (some size and mode: the mode's directory bit is not stated). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.os.IgnoringEINTR
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.ModelMode
public import Proof.os.ErrorOk
public import Proof.os.ForLoeb
public import Proof.internal.filepathlite.Lexical
public import Spec.os.OpenFileS
public import Proof.os.SharedExt
public import Proof.os.PathKindS
public import Proof.os.PathParent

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

/-- `model.stat(op, p)` of the directory `J` (a spine to it): a `fileStat`, or an error. -/
theorem os.model.modelStat.wp_proofStatDirS (op p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (App (Val (@! os.modelStat)) (Val #op)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc ∗
        ((∃ (fs : Loc) (sz : w64), ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStat fs sz) ∨
         ⌜err ≠ interface.nil⌝) }} := by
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
  -- PORT: which stub? (OpenDirS)
  wp_apply wp_osOpenDirS R p J dq t s0 qc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hk as %fd %e %hres Hperm Hp Hfd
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
    wp_apply os.modelMode.wp_proof as %x
    ipersist name
    ipersist size
    ipersist mode
    imodintro
    wp_for_post
    iapply HΦ
    iframe
    ileft
    iexists «$r0_ptr», _
    unfold os.ownFileStat
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitl []
    · iassumption
    isplitl []
    · iexists _; iassumption
    iexists _
    iassumption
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
    ipureintro; intro hc; cases hc

/-- `model.stat(op, d/b)` of a name holding nothing (a fraction of a claim on names containing
`b`): an error, no effect. -/
theorem os.model.wp_stat_absentS (op d b : GoString) (R : Roots) (j : Ino) (N : NameSet)
    (dq dqn : DFrac) (h : NamesH) (qc : Qp) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (App (Val (@! os.modelStat)) (Val #op)) (Val #(child d b)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ ⌜err ≠ interface.nil⌝ }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  imod osLogLb_0 with #Hlb
  icases osPathS_pathIn_keep R d dq j $$ Hp with ⟨%hpin, Hp⟩
  try wp_auto
  wp_stub os.fsPathKind.impl
  wp_apply wp_osPathKindS R (child d b) (pathIn_child hpin.2 hb) CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi as %k %hk
  have hk2 : k ≠ W64 2 := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  try wp_auto
  try rw [decide_eq_false hk2]
  try wp_auto
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  -- PORT: which stub? (OpenAbsentS)
  wp_apply wp_osOpenAbsentS R d b j N dq dqn h t s0 qc (W64 0x80000)
    (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide) hb hN hi CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %e %he Hperm Hp Hn
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn HΦ [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  rw [decide_eq_false (show e ≠ W64 0 from he)]
  try wp_auto
  wp_apply os.modelErrno.wp_proof
  try wp_auto
  wp_apply os.modelPathError.wp_proof
  iintro %pe
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe
  ipureintro; intro hc; cases hc

/-- `model.stat(op, d/b)` of the regular file `i` (a fraction of a claim on names containing `b`,
and of the file's `OsMeta`): a `fileStat` of the file's size, or an error. -/
theorem os.model.wp_stat_fileS (op d b : GoString) (R : Roots) (j i : Ino) (N : NameSet)
    (dq dqn dqm : DFrac) (h : NamesH) (m : OsMeta) (qc : Qp) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = some (.file i)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗
        osMeta i dqm m }}
      (App (App (Val (@! os.modelStat)) (Val #op)) (Val #(child d b)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ osMeta i dqm m ∗
        ((∃ fs : Loc, ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStat fs (W64 m.size)) ∨
         ⌜err ≠ interface.nil⌝) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm, Hm⟩
  imod osLogLb_0 with #Hlb
  icases osPathS_pathIn_keep R d dq j $$ Hp with ⟨%hpin, Hp⟩
  try wp_auto
  wp_stub os.fsPathKind.impl
  wp_apply wp_osPathKindS R (child d b) (pathIn_child hpin.2 hb) CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi as %k %hk
  have hk2 : k ≠ W64 2 := by rcases hk with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  try wp_auto
  try rw [decide_eq_false hk2]
  try wp_auto
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn Hm HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  -- PORT: which stub? (OpenFileS)
  wp_apply wp_osOpenFileS R d b j i N dq dqn h t s0 qc (W64 0x80000)
    (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) hb hN hi
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %fd %e %hres Hperm Hp Hn Hfd
  by_cases he4 : e = W64 4
  · iclear Hfd
    rw [decide_eq_true he4]
    try wp_auto
    try rw [os.fileStat_ty_eq]
    wp_for_post
    inext
    iapply IH $$ Hperm Hp Hn Hm HΦ [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  by_cases he0 : e = W64 0
  · subst he0
    try wp_auto
    rw [if_pos (show W64 0 = (0 : w64) from rfl)]
    try wp_auto
    wp_stub os.fsFdKind.impl
    wp_apply wp_osFdKind fd (DFrac.own 1) _ CoPset.subseteq_top $$ Hos Hfd as Hfd
    have hino : (openFd i (W64 0x80000)).ino = i := rfl
    have hF := wp_osFstat (GF := GF) (s := Iris.Stuckness.NotStuck) (E := ⊤) fd (DFrac.own 1) dqm
      (openFd i (W64 0x80000)) m CoPset.subseteq_top
    rw [hino] at hF
    try wp_auto
    wp_stub os.fsFstat.impl
    wp_apply hF $$ Hos Hfd Hm as %sz %ez %hz Hfd Hm
    try wp_auto
    wp_stub os.fsClose.impl
    wp_apply wp_osClose fd (openFd i (W64 0x80000)) CoPset.subseteq_top $$ [Hos Hfd] as %e2 -
    · iframe Hos Hfd; iapply lockToks_unlocked <;> rfl
    by_cases hz4 : ez = W64 4
    · rw [decide_eq_true hz4]
      try wp_auto
      try rw [os.fileStat_ty_eq]
      wp_for_post
      inext
      iapply IH $$ Hperm Hp Hn Hm HΦ [$] [$] [$] [$]
    rw [decide_eq_false hz4]
    try wp_auto
    rcases hz with ⟨rfl, rfl⟩ | ⟨hz0, rfl⟩
    · try rw [decide_eq_true rfl]
      iapply wp_fupd
      try wp_auto
      iStructNamed «$r0»
      try wp_auto
      wp_apply filepathlite.Base.wp_proofLex as %nm _
      try wp_auto
      wp_apply os.modelMode.wp_proof as %x
      ipersist name
      ipersist size
      ipersist mode
      imodintro
      wp_for_post
      iapply HΦ
      iframe
      ileft
      iexists «$r0_ptr»
      unfold os.ownFileStat
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitl []
      · iassumption
      isplitl []
      · iexists _; iassumption
      iexists _
      iassumption
    · rw [decide_eq_false (show ez ≠ W64 0 from hz0)]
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
      ipureintro; intro hc; cases hc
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
    ipureintro; intro hc; cases hc

/-- `os.Stat(p)` of the directory `J` (a spine to it): a `fileStat`, or an error. -/
theorem os.Stat.wp_proofDirS (p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Stat)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc ∗
        ((∃ (fs : Loc) (sz : w64), ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStat fs sz) ∨
         ⌜err ≠ interface.nil⌝) }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.modelStat.wp_proofStatDirS $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- `os.Lstat(p)` of the directory `J` (a spine to it): a `fileStat`, or an error. -/
theorem os.Lstat.wp_proofDirS (p : GoString) (R : Roots) (J : Ino) (dq : DFrac) (qc : Qp) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq J ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Lstat)) (Val #p))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R p dq J ∗
        osCallPerm (callKey R p) qc ∗
        ((∃ (fs : Loc) (sz : w64), ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStat fs sz) ∨
         ⌜err ≠ interface.nil⌝) }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.modelStat.wp_proofStatDirS $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- `os.Stat(d/b)` of a name holding nothing (a fraction of a claim on names containing `b`): an
error, no effect. -/
theorem os.Stat.wp_proofAbsentS (d b : GoString) (R : Roots) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (qc : Qp) (hb : NameOk b) (hN : N.Mem b) (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (Val (@! os.Stat)) (Val #(child d b)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ ⌜err ≠ interface.nil⌝ }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.wp_stat_absentS _ d b R j N dq dqn h qc hb hN hi $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- `os.Lstat(d/b)` of a name holding nothing: an error, no effect. -/
theorem os.Lstat.wp_proofAbsentS (d b : GoString) (R : Roots) (j : Ino) (N : NameSet) (dq dqn : DFrac)
    (h : NamesH) (qc : Qp) (hb : NameOk b) (hN : N.Mem b) (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (Val (@! os.Lstat)) (Val #(child d b)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ ⌜err ≠ interface.nil⌝ }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.wp_stat_absentS _ d b R j N dq dqn h qc hb hN hi $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

/-- `os.Stat(d/b)` of the regular file `i` (a fraction of a claim on names containing `b`, and of
the file's `OsMeta`): a `fileStat` of its size, or an error. -/
theorem os.Stat.wp_fileS (d b : GoString) (R : Roots) (j i : Ino) (N : NameSet)
    (dq dqn dqm : DFrac) (h : NamesH) (m : OsMeta) (qc : Qp) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = some (.file i)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗
        osMeta i dqm m }}
      (App (Val (@! os.Stat)) (Val #(child d b)))
    {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
        osNames j N dqn h ∗ osCallPerm (callKey R d) qc ∗ osMeta i dqm m ∗
        ((∃ fs : Loc, ⌜err = interface.nil ∧
            fi = interface.mkOk (go.GoType.PointerType os.fileStat.ty) #fs⌝ ∗
            os.ownFileStat fs (W64 m.size)) ∨
         ⌜err ≠ interface.nil⌝) }} := by
  wp_start as Hpre
  try wp_auto
  wp_apply os.model.wp_stat_fileS _ d b R j i N dq dqn dqm h m qc hb hN hi $$ Hpre as %fi %err Hpost
  try wp_auto
  iapply HΦ
  iexact Hpost

end proof

end EtcdGrove
end Perennial
