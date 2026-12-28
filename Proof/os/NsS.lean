/-
Specs of `os`'s trusted models (`TrustedCode/os.lean`) on the directory tree in its shared mode
(`GooseLang/Ext/Fs/TreeShared.lean`; `notes/wal-fsext-i2-design.md`), for the calls that change no
claim (plain triples, no atomic update): `OpenFile` of an existing file without `O_TRUNC` (any
access mode: the WAL's `LockFile(O_WRONLY)`, `openWALFiles`' `O_RDWR`/`O_RDONLY`), `OpenFile`/`Open`
read-only of a directory (a shared directory fd, holding nothing), `(*File).Readdirnames(-1)` of
such an fd (exact on the names of a claim the caller shows, a fraction of it; any valid name
elsewhere), and its `Close`. Each attempt is a `CallBegin` with a fraction `qc` of the call
permission, which comes back. Lean-first (no Rocq counterpart); the legacy counterparts are
`Proof/os/Ns.lean`'s.
-/
module

public import Proof.os.IgnoringEINTR
public import Proof.os.ForLoeb
public import Spec.os.OpenFileS
public import Proof.os.File__Close
public import Proof.os.SharedExt
public import Proof.os.ErrorOk
public import Proof.os.Off
public import Proof.os.ErrnoPathErr
public import Proof.os.WrapErrnoKnown
public import GooseLang.Ext.Fs.NoErrSpecsOpenFile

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

/-- `os.OpenFile(d/b, flag, perm)` of a name holding the file `i`, `flag` without `O_TRUNC`, with
a fraction of a claim on names containing `b`: a fresh fd on `i` with `flag`'s access mode, or an
error. Nothing is logged (an `O_CREAT` of an existing file creates nothing). -/
theorem os.OpenFile.wp_proofFileS (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j i : Ino)
    (N : NameSet) (dq dqn : DFrac) (h : NamesH) (qc : Qp)
    (hfl : OpenFlagsOk (flag ||| W64 0x80000).toNat)
    (htr : (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0) (hpc : os.CreatePermOk flag perm) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = some (.file i)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osNames j N dqn h ∗
        osCallPerm (callKey R d) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil ∧ 0 ≤ fd.toInt⌝ ∗ os.ownFile f fd (child d b) (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err ∗
           ∃ e : w64, ⌜e ≠ 0⌝ ∗ os.errnoPathErr err e ∗
             ⌜¬ (FsNoErrOn (· = child d b) ∧ PathFits (child d b))⌝) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_create_perm hpc
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl htr ⊢
  imod osNames_next R j _ _ h CoPset.subseteq_top $$ Hsi Hn with ⟨Hn, #Hlb⟩
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc h.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  (try wp_auto)
  wp_apply +noauto wp_osOpenFileSW R d b j i N dq dqn h t s0 qc fl hfl htr hb hN hi
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %fd %e %hres %hW Hperm Hp Hn Hfd
  by_cases he0 : e = W64 0
  · subst he0
    have hfd0 : 0 ≤ fd.toInt := by rcases hres with ⟨-, h⟩ | ⟨h, -⟩; exact h; exact absurd rfl h
    ihave Hfd := (show (if W64 0 = (0 : w64) then osFd (GF := GF) fd (DFrac.own 1)
        (openFd i fl) else emp) ⊢ osFd fd (DFrac.own 1) (openFd i fl)
      by split
         · iintro H; iexact H
         · exact absurd rfl ‹_›) $$ Hfd
    try wp_auto
    os_newfile
    wp_for_post_core
    iapply wp_fupd
    try wp_auto
    ipersist name
    ipersist f
    ipersist nonblock
    ipersist appendMode
    imodintro
    iapply HΦ
    iframe
    ileft
    iexists fd
    iframe
    isplitr
    · ipureintro; exact ⟨rfl, hfd0⟩
    unfold os.ownFile os.ownOff
    isplitr [off]
    · iexists _
      iframe
      (repeat' isplitl []) <;> iassumption
    · iexists _
      isplitl []
      · iexact f
      (try rw [show (W64 0 : w64) = 0 from rfl])
      iexact off
  · iclear Hfd
    have hfd : fd = -1 := by rcases hres with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h he0; exact h
    subst hfd
    try wp_auto
    rw [decide_eq_false (show e ≠ W64 0 from he0)]
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      try rw [os.file_ty_eq]
      try rw [os.File_ty_eq]
      wp_for_post
      inext
      iapply IH $$ Hperm Hp Hn HΦ [$] [$] [$] [$] [$]
    rw [decide_eq_false (show e ≠ W64 4 from he4)]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply os.wp_pathError_errnoV as %err #Herr
    ihave %hne := os.errnoPathErr_ne err e $$ Herr
    wp_for_post
    iapply HΦ
    iframe
    iright
    isplitr
    · ipureintro; exact ⟨hne, rfl⟩
    isplitl []
    · iapply (os.errnoPathErr_fmtErrorOkOrNil err e he0) $$ Hsys Herr
    iexists e
    iframe Herr
    ipureintro
    refine ⟨he0, ?_⟩
    rcases hW he0 with h4 | h4
    · exfalso; apply he4; rw [h4]; rfl
    · exact h4

/-- `os.OpenFile(p, O_RDONLY, perm)` of the directory `j` (a spine to it): a shared directory fd,
not read, holding nothing; or a `*PathError` of a nonzero errno other than `ENOENT` (the directory is in the tree). -/
theorem os.OpenFile.wp_proofDirErrS (p : GoString) (perm : w32) (R : Roots) (j : Ino) (dq : DFrac)
    (qc : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #p)) (Val #(W64 0))) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗ osDirFdS fd j .idle) ∨
         (∃ e : w64, ⌜e ≠ 0 ∧ f = null ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e)) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osLogLb_0 with #Hlb
  wp_create_perm_lit
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HΦ
  wp_for_step
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  rw [show (W64 0 ||| W64 524288) = flRO from by decide]
  (try wp_auto)
  -- PORT: which stub? (OpenDirS)
  wp_apply wp_osOpenDirS R p j dq t s0 qc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hk as %fd %e %hres Hperm Hp Hfd
  by_cases he0 : e = W64 0
  · subst he0
    ihave Hfd := Hfd $$ %rfl
    rw [decide_eq_true rfl]
    try wp_auto
    os_newfile
    wp_for_post_core
    iapply wp_fupd
    try wp_auto
    ipersist name
    ipersist f
    ipersist nonblock
    ipersist appendMode
    imodintro
    iapply HΦ
    iframe
    ileft
    iexists fd
    iframe
    isplitr
    · ipureintro; rfl
    unfold os.ownFile os.ownOff
    isplitr [off]
    · iexists _
      iframe
      (repeat' isplitl []) <;> iassumption
    · iexists _
      isplitl []
      · iexact f
      (try rw [show (W64 0 : w64) = 0 from rfl])
      iexact off
  · iclear Hfd
    rw [decide_eq_false he0]
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      try rw [os.file_ty_eq]
      try rw [os.File_ty_eq]
      wp_for_post
      inext
      iapply IH $$ Hperm Hp HΦ [$] [$] [$] [$] [$]
    · rw [decide_eq_false he4]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply os.wp_pathError_errnoV as %err #Herr
      wp_for_post
      iapply HΦ
      iframe
      iright
      iexists e
      iframe Herr
      ipureintro
      rcases hres with ⟨h0, -⟩ | ⟨-, hne, -⟩
      · exact absurd h0 he0
      · exact ⟨he0, rfl, hne⟩

/-- `os.OpenFile(p, O_RDONLY, perm)` of the directory `j` (a spine to it): a shared directory fd,
not read, holding nothing; or an error. -/
theorem os.OpenFile.wp_proofDirS (p : GoString) (perm : w32) (R : Roots) (j : Ino) (dq : DFrac)
    (qc : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #p)) (Val #(W64 0))) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗ osDirFdS fd j .idle) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝) }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osLogLb_0 with #Hlb
  wp_create_perm_lit
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HΦ
  wp_for_step
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  rw [show (W64 0 ||| W64 524288) = flRO from by decide]
  (try wp_auto)
  -- PORT: which stub? (OpenDirS)
  wp_apply wp_osOpenDirS R p j dq t s0 qc CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hp Hk as %fd %e %hres Hperm Hp Hfd
  by_cases he0 : e = W64 0
  · subst he0
    ihave Hfd := Hfd $$ %rfl
    rw [decide_eq_true rfl]
    try wp_auto
    os_newfile
    wp_for_post_core
    iapply wp_fupd
    try wp_auto
    ipersist name
    ipersist f
    ipersist nonblock
    ipersist appendMode
    imodintro
    iapply HΦ
    iframe
    ileft
    iexists fd
    iframe
    isplitr
    · ipureintro; rfl
    unfold os.ownFile os.ownOff
    isplitr [off]
    · iexists _
      iframe
      (repeat' isplitl []) <;> iassumption
    · iexists _
      isplitl []
      · iexact f
      (try rw [show (W64 0 : w64) = 0 from rfl])
      iexact off
  · iclear Hfd
    rw [decide_eq_false he0]
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      try rw [os.file_ty_eq]
      try rw [os.File_ty_eq]
      wp_for_post
      inext
      iapply IH $$ Hperm Hp HΦ [$] [$] [$] [$] [$]
    · rw [decide_eq_false he4]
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
      ipureintro; exact ⟨(fun h => by cases h), rfl⟩

/-- `os.Open(p)` of the directory `j`: `OpenFile(p, O_RDONLY, 0)`. -/
theorem os.Open.wp_proofDirS (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc }}
      (App (Val (@! os.Open)) (Val #p))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗ osDirFdS fd j .idle) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝) }} := by
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  wp_apply os.OpenFile.wp_proofDirS p (W32 0) R j dq qc $$ [Hinv Hsi Hp Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> iassumption
  try wp_auto
  iapply HΦ
  iexact Hr

/-- `f.Close()` of a shared directory fd: any error, one `fmt` formats by its `Error()`
(`fmtErrorOkOrNil`; fmt soundness, 2026-11-18); the fd gone. -/
theorem os.File.Close.wp_proofDirS (f : Loc) (fd : w64) (name : GoString) (j : Ino) (ph : DirPhS) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name (DFrac.own 1) ∗ osDirFdS fd j ph }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Close")) (Val #()))
    {{ (err : GoInterface), RET #err; EtcdGrove.fmtErrorOkOrNil err ∗ EtcdGrove.osErrKnown err }} := by
  unfold os.ownFile
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, Hosfd⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  ihave %hnn := typedPointsto_not_null _ _ _ $$ Hf
  try wp_auto
  rw [decide_eq_false hnn]
  try wp_auto
  ihave %hfd0 := osDirFdS_nonneg _ _ _ $$ Hosfd
  rw [decide_eq_false (show fd ≠ W64 (-1) by rintro rfl; exact absurd hfd0 (by decide))]
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKindDirS fd j ph CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  wp_stub os.fsDirClose.impl
  wp_apply wp_osDirCloseS fd j ph CoPset.subseteq_top $$ Hinv Hosfd as %e
  by_cases he : e = W64 0
  · rw [decide_eq_true he]
    try wp_auto
    iapply HΦ
    isplitl []
    · iapply EtcdGrove.fmtErrorOkOrNil_nil
    · iapply EtcdGrove.osErrKnown_nil
  · rw [decide_eq_false he]
    try wp_auto
    wp_apply os.wp_wrapErrno_okK _ inner name e he $$ Hn Hsys
    iintro %err %hne #Hpe #Hk
    try wp_auto
    iapply HΦ
    isplitl []
    · iapply EtcdGrove.fmtErrorOkOrNil_of $$ Hpe
    · iexact Hk

/-- What a caller knows of the names `N` of the directory `j` from a resource `F`, in every state the shared history allows
(`Fs.NamesView`): a fraction of a claim on `N` (`os.namesKnown_of_claim`), or two claims (`os.namesKnown_pair`).
(p2-su-main, 2026-12-24) -/
def os.namesKnown (F : IProp GF) (j : Ino) (N : NameSet) (nx : Nat) (cur : GoString → Option Node) : Prop :=
  ∀ (st : OsState) (Γn : GMap (Ino × NameSet) NamesH), NamesCoh (st.fs.treeDur, st.fs.metaLog) Γn →
    ⊢ gAuth (gooseOsGS (L := hG.goose_localGS)) (gooseOsGS (L := hG.goose_localGS)).γn Γn -∗ F -∗ ⌜NamesView st j N nx cur⌝

theorem os.namesKnown_of_claim (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) :
    os.namesKnown (GF := GF) (hG := hG) (osNames j N dq h) j N h.next (fun b => h.cur !! b) := by
  intro st Γn hcoh
  iintro HA Hn
  icases osNames_auth _ hcoh j N dq h $$ HA Hn with %h1
  ipureintro; exact namesView_of_namesOf h1

/-- A name of one claim and a name of another (or of the same, by two fractions of it). -/
theorem os.namesKnown_pair (j : Ino) (N1 N2 : NameSet) (dq1 dq2 : DFrac) (h1 h2 : NamesH) (b1 b2 : GoString)
    (hb1 : N1.Mem b1) (hb2 : N2.Mem b2) :
    os.namesKnown (GF := GF) (hG := hG) iprop(osNames j N1 dq1 h1 ∗ osNames j N2 dq2 h2) j (.only [b1, b2])
      (max h1.next h2.next) (fun b => if b = b1 then h1.cur !! b else h2.cur !! b) := by
  intro st Γn hcoh
  iintro HA ⟨Hn1, Hn2⟩
  icases osNames_auth _ hcoh j N1 dq1 h1 $$ HA Hn1 with %e1
  icases osNames_auth _ hcoh j N2 dq2 h2 $$ HA Hn2 with %e2
  ipureintro
  exact (namesView_of_namesOf e1).pair (namesView_of_namesOf e2) hb1 hb2

/-- `f.Readdirnames(n)`, `n ≤ 0`, of a shared directory fd not yet read, with a resource `F` that shows what
the names `N` of its directory are (`os.namesKnown`) and a spine to it (`osPathS`, given back: the directory is in the tree,
so no `ENOENT`): every name returned is valid; a name of `N` is returned iff it is there, at most
once; or an error, only where the file system may fail on some inode (`¬ FsNoErrIno`; hNS H7,
N1-b). -/
theorem os.File.Readdirnames.wp_proofDirKnownS (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac)
    (R : Roots) (dqp : DFrac) (j : Ino) (N : NameSet) (F : IProp GF) (nx : Nat)
    (cur : GoString → Option Node) (hF : os.namesKnown (GF := GF) (hG := hG) F j N nx cur) (n : w64) (hn : sint.Z n ≤ 0) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ os.ownFile (GF := GF) f fd name dqf ∗
        os.ownOff (GF := GF) f (W64 0) ∗ osDirFdS fd j .idle ∗ F ∗
        osPathS R name dqp j }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); os.ownFile f fd name dqf ∗
        F ∗ osPathS R name dqp j ∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
              (∀ b, N.Mem b → ((cur b).isSome ↔ b ∈ names)) ∧
              (∀ b, N.Mem b → names.count b ≤ 1) ∧ names.length ≤ 2 ^ 44⌝ ∗ sl ↦* names ∗
            osDirFdS fd j .done) ∨
         ((∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e ∗ ⌜¬ FsNoErrIno⌝) ∗
            ∃ r0 rs, osDirFdS fd j (.reading N r0 rs))) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, #Hsi, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Hoff⟩, Hosfd, Hcl, Hpth⟩
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z n by
    rw [show sint.Z (W64 0) = 0 from rfl]; omega)]
  icombine Hf Hf' gives %hin
  cases hin
  try wp_auto
  try rw [show decide ((W64 0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  iclear Hoff
  wp_apply wp_slice_literal (V := GoString) []
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, Hcap⟩
  simp only [go.arrayLiteralSize, List.foldl]
  obtain ⟨fresh, hfresh⟩ : ∃ b : Bool, b = true := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs : List GoString, rs = [] := ⟨_, rfl⟩
  obtain ⟨r0, -⟩ : ∃ r0 : Nat, r0 = 0 := ⟨_, rfl⟩
  ihave Hosfd : osDirFdS fd j (if fresh then .idle else .reading N r0 rs) $$ [Hosfd]
  · subst hfresh; simp only [↓reduceIte]; iexact Hosfd
  generalize hsl0 : slice.mk _ _ _ = sl0
  ihave Hsl : sl0 ↦* rs.reverse $$ [Hsl]
  · subst hrs; rw [List.reverse_nil]; iexact Hsl
  ihave Hp : ⌜(fresh = true → rs = []) ∧ (fresh = false → nx ≤ r0) ∧
      (∀ b ∈ rs, NameOk b ∧ (N.Mem b → (cur b).isSome)) ∧
      (∀ b, N.Mem b → rs.count b ≤ 1) ∧ rs.length ≤ 2 ^ 44⌝ $$ []
  · ipureintro; subst hrs hfresh; simp
  clear hfresh hrs hsl0
  wp_for_bind
  iloeb as IH generalizing %fresh %rs %r0 %sl0 Hp Hosfd Hsl Hcap Hcl Hpth
  wp_for_step
  icases Hp with %Hp
  obtain ⟨hfr, hr0, hin, hcnt, hlen⟩ := Hp
  try wp_auto
  wp_stub os.fsDirReadNext.impl
  wp_apply wp_osDirReadNextViewS R fd j N r0 rs fresh iprop(F ∗ osPathS R name dqp j) nx cur
    (fun st => st.lookup name = some (.dir j)) False
    (fun st Γn hR hcoh => by
      iintro HA ⟨HF, Hp⟩
      icases hF st Γn hcoh $$ HA HF with %h1
      icases osPathS_lookup hR hcoh name dqp j $$ HA Hp with %h2
      ipureintro; exact ⟨h1, h2⟩)
    (fun st _ hl hr => hr (reach_of_lookup hl)) hfr hr0 (fun _ => N) (fun _ _ h => h) CoPset.subseteq_top
    CoPset.subseteq_top $$ Hinv Hsi Hosfd [Hcl Hpth] as %v ⟨Hcl, Hpth⟩ ⟨%r0', %hr1, %hr2, Hv⟩
  · iframe
  icases Hv with (⟨%b, %hv, Hosfd⟩ | ⟨%hv, Hosfd⟩ | ⟨%e, %hv, Hosfd⟩)
  · obtain ⟨rfl, hb, hbr, -⟩ := hv
    try wp_auto
    ihave %hsl := ownSlice_len _ _ _ $$ Hsl
    by_cases hbig : sint.Z (W64 17592186044416) ≤ sint.Z sl0.len
    · rw [decide_eq_true hbig]
      try wp_auto
      wp_for
      wp_for_post
      iframe
    rw [decide_eq_false hbig]
    have hlt' : rs.length < 2 ^ 44 := by
      rw [List.length_reverse] at hsl
      word
    try wp_auto
    wp_apply wp_slice_literal (V := GoString) [b]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hsl $Hcap $Hsl1] as %sl' ⟨Hsl, Hcap, -⟩
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ %false %(b :: rs) %r0' %sl' [] [Hosfd] [Hsl] Hcap Hcl Hpth HΦ Hfd [$] [$] [$] [$]
    · ipureintro
      refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_, ?_, ?_, ?_⟩
      · cases fresh
        · rw [hr1 rfl]; exact hr0 rfl
        · exact hr2 rfl
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨hb, fun hm => (hbr hm).1⟩
        · exact hin x hx
      · intro x hx
        rw [List.count_cons]
        by_cases hxb : x = b
        · subst hxb
          have := (hbr hx).2
          rw [List.count_eq_zero_of_not_mem this]; simp
        · simp only [beq_iff_eq, Ne.symm hxb, ↓reduceIte, Nat.add_zero]; exact hcnt x hx
      · rw [List.length_cons]; omega
    · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hosfd
    · rw [List.reverse_cons]; iexact Hsl
  · obtain ⟨rfl, hall⟩ := hv
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe
    isplitl []
    · (repeat' isplitl []) <;> iassumption
    ileft
    iexists rs.reverse
    iframe
    ipureintro
    refine ⟨rfl, fun x hx => (hin x (List.mem_reverse.1 hx)).1, fun x hx => ?_, fun x hx => ?_,
      by rw [List.length_reverse]; exact hlen⟩
    · rw [List.mem_reverse]
      exact ⟨hall x hx, fun hm => (hin x hm).2 hx⟩
    · rw [List.count_reverse]; exact hcnt x hx
  · obtain ⟨he, rfl, hgn, hio⟩ := hv
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ %false %rs %r0' %sl0 [] [Hosfd] Hsl Hcap Hcl Hpth HΦ Hfd [$] [$] [$] [$]
      · ipureintro
        refine ⟨fun h => absurd h Bool.false_ne_true, fun _ => ?_, hin, hcnt, hlen⟩
        cases fresh
        · rw [hr1 rfl]; exact hr0 rfl
        · exact hr2 rfl
      · simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hosfd
    · rw [decide_eq_false he4]
      try wp_auto
      rw [decide_eq_false (show ¬ e = W64 0 from he)]
      try wp_auto
      wp_apply os.modelWrapErrno.wp_proofErrno _ inner name e $$ Hn as %err #Herr
      wp_for_post
      iapply HΦ
      iframe
      isplitl []
      · (repeat' isplitl []) <;> iassumption
      iright
      isplitr
      · iexists e; iframe Herr; ipureintro; exact ⟨⟨he, fun h => hgn h⟩, fun hni => hgn (hio hni)⟩
      iexists r0', rs
      iexact Hosfd

/-- `f.Readdirnames(n)`, `n ≤ 0`, of a shared directory fd not yet read, with a fraction of a claim
on names `N` of its directory and a spine to it (`osPathS`, given back: the directory is in the tree,
so no `ENOENT`): every name returned is valid; a name of `N` is returned iff it is there, at most
once; or an error, only where the file system may fail on some inode (`¬ FsNoErrIno`; hNS H7,
N1-b). -/
theorem os.File.Readdirnames.wp_proofDirS (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac)
    (R : Roots) (dqp : DFrac) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (n : w64)
    (hn : sint.Z n ≤ 0) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ os.ownFile (GF := GF) f fd name dqf ∗
        os.ownOff (GF := GF) f (W64 0) ∗ osDirFdS fd j .idle ∗ osNames j N dq h ∗
        osPathS R name dqp j }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); os.ownFile f fd name dqf ∗
        osNames j N dq h ∗ osPathS R name dqp j ∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
              (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
              (∀ b, N.Mem b → names.count b ≤ 1) ∧ names.length ≤ 2 ^ 44⌝ ∗ sl ↦* names ∗
            osDirFdS fd j .done) ∨
         ((∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e ∗ ⌜¬ FsNoErrIno⌝) ∗
            ∃ r0 rs, osDirFdS fd j (.reading N r0 rs))) }} := by
  exact os.File.Readdirnames.wp_proofDirKnownS f fd name dqf R dqp j N (osNames j N dq h) h.next (fun b => h.cur !! b)
    (os.namesKnown_of_claim j N dq h) n hn

end proof

end EtcdGrove
end Perennial
