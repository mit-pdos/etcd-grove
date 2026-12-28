/-
**`os.OpenFile` and `os.WriteFile` of the snapshot directory's `.touch` under its pinned claim** (F1 option 2,
phase B, 2026-12-04; for `bootstrapSnapDirClean.spec`'s `TouchDirAll`, whose `IsDirWriteable` writes `sd/.touch`
empty with `O_CREATE|O_TRUNC`): `Proof/os/OpenFileTruncSN.lean`'s proof of the open, with the claim held whole in the
snapshot directory's invariant and pinned by the caller (`snapPin`, `SnapDirSteps.lean`). Each attempt is a
`CallBegin` and the `Open` step with the invariant opened (`wp_pin_step`); what `.touch` holds there decides the
step (`touchOwn`, the prefix's ownership of a leftover `.touch`, `snapTouchOwn`):
* nothing: a new file is created (`wp_osOpenCreateSN`), its `create` logged, which keeps the no-directory fact
  (`noDirAt_log_touch`) and the name-length fact (`shortAt_log_touch`), and held whole from then on (`trFile_new`); or the open fails with no effect;
* a file, held whole (`trFile`): it is truncated (`wp_osOpenTruncS`), the claim unchanged;
* a directory: the open fails with no effect (`wp_osOpenCreateSN_dir`, `Proof/os/OpenCreateDirN.lean`).
Then `os.WriteFile`'s empty `Write` and `Close` (`Proof/os/WriteFileTrunc.lean`'s proof). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve
public import Proof.os.OpenFileTruncLemmas
public import Proof.os.OpenCreateDirN
public import GooseLang.Ext.Fs.TreeSharedCreateN
public import GooseLang.Ext.Fs.TreeSharedTrunc
public import Proof.os.ErrorOk
public import Proof.os.ForLoeb
public import Spec.os.File__Close
public import Proof.errors.ErrReadable
public import Proof.os.OffLong

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace snapSteps

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

theorem touch_nameOk' : NameOk go!".touch" := by decide

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
  [backend.FsNoErrAll]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]

theorem touch_Nsd : Nsd.Mem go!".touch" :=
  show (NameSet.except snap.snapDirNames).Mem go!".touch" from fun hm => bootSnap.touch_not_snapName _ hm rfl

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
-- (row 6b-2) the caller's publication capability, carried by the prefix's handle
variable {C : IProp GF}
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- The prefix's ownership of a leftover `.touch` (`snapTouchOwn`), at the program's instances. -/
def touchOwn (h : NamesH) : IProp GF :=
  iprop(⌜∀ i, h.cur !! go!".touch" ≠ some (.file i)⌝ ∨
    ∃ i, ⌜h.cur !! go!".touch" = some (.file i)⌝ ∗ trFile i False)

theorem snapTouchOwn_eq (h : NamesH) : snapTouchOwn (GF := GF) h = touchOwn h := by
  unfold snapTouchOwn touchOwn; rw [backend.onFs_eq]

theorem create_writes_touch (J i : Ino) (s0 : Nat) :
    ∀ b, MetaOp.Writes (⟨.create J go!".touch" i, s0⟩ : LogEntry).op J b → b = go!".touch" := by
  intro b hw
  rcases hw with hw | ⟨_, _, hw⟩
  · simp [MetaOp.slots] at hw; first | exact hw.2 | exact hw.symm | exact hw
  · cases hw

/-- See the file header: the open. -/
theorem os.OpenFile.wp_proofSnapTouch (sd : GoString) (flag : w64) (perm : w32) (N : Namespace)
    (P : Ino → NamesH → IProp GF) (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH) (R : Roots) (dq : DFrac)
    (qc : Qp) (hfl : OpenFlagsOk (flag ||| W64 0x80000).toNat)
    (hcr : (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 1)
    (htr : (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 1) (hpm : perm &&& W32 0o600 = W32 0o600) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R sd dq J ∗
        osCallPerm (callKey R sd) qc ∗ P J h ∗ osLogLb h.next ∗ touchOwn h }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child sd go!".touch"))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
        ∃ hc, P J hc ∗ osLogLb hc.next ∗ touchOwn hc ∗
        ((∃ (fd : w64) (i : Ino), ⌜err = interface.nil ∧ 0 ≤ fd.toInt ∧
            hc.cur !! go!".touch" = some (.file i)⌝ ∗
            os.ownFile f fd (child sd go!".touch") (DFrac.own 1) ∗ os.ownOff f (W64 0) ∗
            osFd fd (DFrac.own 1) (openFd i (flag ||| W64 0x80000))) ∨
         ⌜err ≠ interface.nil ∧ f = null⌝ ∗ errReadableOrNil err) }} := by
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
  wp_start as ⟨#Hos, #Hsi, Hp, Hperm, Hpin, #Hlb, Hto⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  ihave HSt : iprop(∃ hc, P J hc ∗ osLogLb hc.next ∗ touchOwn hc) $$ [Hpin Hto]
  · iexists h
    isplitl [Hpin]
    · iexact Hpin
    isplitl []
    · iexact Hlb
    iexact Hto
  iclear Hlb
  wp_create_perm (os.CreatePermOk_of_perm _ hpm)
  wp_for_bind
  iloeb as IH generalizing Hperm Hp HSt HΦ
  wp_for_step
  icases HSt with ⟨%hc, Hpin, #Hlbc, Hto⟩
  icases osCallPerm_child R sd go!".touch" _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply +noauto wp_osCallBeginS R _ qc hc.next CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlbc as %t %s0 %hs Hk Hls
  iclear Hls
  try rw [os.file_ty_eq]
  try rw [os.File_ty_eq]
  try rw [show flag ||| W64 524288 = fl from hfl']
  wp_auto_lc 1
  rcases hcf : hc.cur !! go!".touch" with _ | nd
  · ---------------- nothing at `.touch`: a create
    iclear Hto
    wp_apply +noauto (wp_pin_step "Open" _ sd N P hP J hc) $$ Hlc1 Hpin
      [Hp Hk HΦ «$res0» «$res1» perm flag name]
    iintro %n Hn %hnd0
    iapply wp_osOpenCreateSN R sd go!".touch" J Nsd dq hc t s0 qc fl hfl hcr (.inr hcf) touch_nameOk' touch_Nsd
      (fun J' h' => by rw [hcf] at h'; cases h') hs hP.1 hP.2.1 $$ Hos Hsi Hp Hn Hk
    iintro %fd %e Hperm Hp Hres
    icases Hres with (⟨%i, %hi, -, -⟩ | ⟨%hn', %x, %i, -, Hn, Hm, Hr⟩ | ⟨%he, Hn⟩)
    · rw [hcf] at hi; cases hi
    · -- the file created
      iexists _
      iframe Hn
      isplitr
      · ipureintro
        exact ⟨noDirAt_log_touch hc J n x _ _ hnd0.1 (create_writes_touch J i s0),
          shortAt_log_touch hc J n x _ _ hnd0.2 (create_writes_touch J i s0)⟩
      iintro Hpin #Hlb'
      have hci : (hc.log x (⟨.create J go!".touch" i, s0⟩ : LogEntry)
          (<[go!".touch" := .file i]> hc.cur)).cur !! go!".touch" = some (.file i) := by
        simp only [NamesH.log]; exact GMap.lookup_insert _ _ _
      ihave Hto' : touchOwn (hc.log x (⟨.create J go!".touch" i, s0⟩ : LogEntry)
          (<[go!".touch" := .file i]> hc.cur)) $$ [Hm]
      · unfold touchOwn; iright; iexists i
        isplitr
        · ipureintro; exact hci
        iapply trFile_new $$ Hm
      icases Hr with (%he | ⟨%he, Hfd⟩)
      · obtain ⟨he0, rfl⟩ := he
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
          iapply IH $$ Hperm Hp [Hpin Hto'] HΦ [$] [$] [$] [$] [$]
          iexists _
          isplitl [Hpin]
          · iexact Hpin
          isplitl []
          · iexact Hlb'
          iexact Hto'
        rw [decide_eq_false (show e ≠ W64 4 from he4)]
        try wp_auto
        wp_apply os.modelErrno.wp_proof
        try wp_auto
        wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
        try wp_auto
        wp_for_post
        iapply HΦ
        iframe Hp Hperm
        iexists _
        isplitl [Hpin]
        · iexact Hpin
        isplitl []
        · iexact Hlb'
        isplitl [Hto']
        · iexact Hto'
        iright
        isplitr
        · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
        iapply (EtcdGrove.errReadableOrNil_of _) $$ Hok
      · obtain ⟨rfl, hfd0⟩ := he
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
        iframe Hp Hperm
        iexists _
        isplitl [Hpin]
        · iexact Hpin
        isplitl []
        · iexact Hlb'
        isplitl [Hto']
        · iexact Hto'
        ileft
        iexists fd, i
        iframe
        isplitr
        · ipureintro; exact ⟨rfl, hfd0, hci⟩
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
    · -- an error, no effect
      iexists hc
      iframe Hn
      isplitr
      · ipureintro; exact hnd0
      iintro Hpin #Hlb'
      ihave Hto' : touchOwn hc $$ []
      · unfold touchOwn; ileft; ipureintro; intro i hi; rw [hcf] at hi; cases hi
      obtain ⟨he0, rfl⟩ := he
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
        iapply IH $$ Hperm Hp [Hpin Hto'] HΦ [$] [$] [$] [$] [$]
        iexists _
        isplitl [Hpin]
        · iexact Hpin
        isplitl []
        · iexact Hlb'
        iexact Hto'
      rw [decide_eq_false (show e ≠ W64 4 from he4)]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hp Hperm
      iexists _
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlb'
      isplitl [Hto']
      · iexact Hto'
      iright
      isplitr
      · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
      iapply (EtcdGrove.errReadableOrNil_of _) $$ Hok
  rcases nd with i | J'
  · ---------------- a file at `.touch`, held whole: a truncation
    iunfold touchOwn at Hto
    icases Hto with (%hnf | ⟨%i', %hi', Htr⟩)
    · exact absurd hcf (hnf i)
    have hii : i' = i := by rw [hcf] at hi'; cases hi'; rfl
    subst hii
    isimp only [trFile] at Htr
    icases Htr with ⟨%m, %bs, Hm, Hb, -, %hmb⟩
    ihave Hc := mcellsAny_of_empty (GF := GF) m.maps hmb.2.2.1 0 (pageEnd m.size)
    wp_apply +noauto (wp_pin_step "Open" _ sd N P hP J hc) $$ Hlc1 Hpin
      [Hp Hk Hm Hb Hc HΦ «$res0» «$res1» perm flag name]
    iintro %n Hn %hnd0
    iapply wp_osOpenTruncS R sd go!".touch" J i' Nsd dq (DFrac.own 1) hc t s0 qc fl m bs
      hfl htr touch_nameOk' touch_Nsd hcf hmb.1 hP.1 hP.2.1
      $$ Hos Hsi Hp Hn Hk Hm Hb Hc
    iintro %fd %e %hres Hperm Hp Hn Htr Hfd
    iexists hc
    iframe Hn
    isplitr
    · ipureintro; exact hnd0
    iintro Hpin #Hlb'
    by_cases he0 : e = W64 0
    · subst he0
      have hfd0 : 0 ≤ fd.toInt := by rcases hres with ⟨-, h⟩ | ⟨h, -⟩; exact h; exact absurd rfl h
      ihave Hfd := (show (if W64 0 = (0 : w64) then osFd (GF := GF) fd (DFrac.own 1)
          (openFd i' fl) else emp) ⊢ osFd fd (DFrac.own 1) (openFd i' fl)
        by split
           · iintro H; iexact H
           · exact absurd rfl ‹_›) $$ Hfd
      icases Htr with (⟨%he, -⟩ | ⟨%n', Hd⟩)
      · exact absurd rfl he
      ihave Hto' : touchOwn hc $$ [Hd]
      · unfold touchOwn; iright; iexists i'
        isplitr
        · ipureintro; exact hcf
        iapply trFile_of_rsDone i' m n' _ hmb.2.2.1 hmb.2.2.2.1 hmb.2.2.2.2.2.1 $$ Hd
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
      iframe Hp Hperm
      iexists _
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlb'
      isplitl [Hto']
      · iexact Hto'
      ileft
      iexists fd, i'
      iframe
      isplitr
      · ipureintro; exact ⟨rfl, hfd0, hcf⟩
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
      ihave Hm : trFile i' False $$ [Htr]
      · icases Htr with (⟨-, Hm, Hb, -⟩ | ⟨%n', Hd⟩)
        · ihave Hc := mcellsAny_of_empty (GF := GF) m.maps hmb.2.2.1 0 m.size
          unfold trFile; iexists m, bs; iframe; isplitl [Hc]; · iexact Hc
          ipureintro; exact ⟨hmb.1, False.elim, hmb.2.2⟩
        · iapply trFile_of_rsDone i' m n' False hmb.2.2.1 hmb.2.2.2.1 hmb.2.2.2.2.2.1 $$ Hd
      ihave Hto' : touchOwn hc $$ [Hm]
      · unfold touchOwn; iright; iexists i'
        isplitr
        · ipureintro; exact hcf
        iexact Hm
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
        iapply IH $$ Hperm Hp [Hpin Hto'] HΦ [$] [$] [$] [$] [$]
        iexists _
        isplitl [Hpin]
        · iexact Hpin
        isplitl []
        · iexact Hlb'
        iexact Hto'
      rw [decide_eq_false (show e ≠ W64 4 from he4)]
      try wp_auto
      wp_apply os.modelErrno.wp_proof
      try wp_auto
      wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
      try wp_auto
      wp_for_post
      iapply HΦ
      iframe Hp Hperm
      iexists _
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlb'
      isplitl [Hto']
      · iexact Hto'
      iright
      isplitr
      · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
      iapply (EtcdGrove.errReadableOrNil_of _) $$ Hok
  · ---------------- a directory at `.touch`: the open fails
    iunfold touchOwn at Hto
    icases Hto with (%hnf | ⟨%i', %hi', -⟩)
    rotate_left
    · rw [hcf] at hi'; cases hi'
    wp_apply +noauto (wp_pin_step "Open" _ sd N P hP J hc) $$ Hlc1 Hpin
      [Hp Hk HΦ «$res0» «$res1» perm flag name]
    iintro %n Hn %hnd0
    iapply wp_osOpenCreateSN_dir R sd go!".touch" J J' Nsd dq (DFrac.own 1) hc t s0 qc fl hfl hcr
      touch_nameOk' touch_Nsd (.inl hcf) hP.1 hP.2.1 $$ Hos Hsi Hp Hn Hk
    iintro %e %he0 Hperm Hp Hn
    iexists hc
    iframe Hn
    isplitr
    · ipureintro; exact hnd0
    iintro Hpin #Hlb'
    ihave Hto' : touchOwn hc $$ []
    · unfold touchOwn; ileft; ipureintro; exact hnf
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
      iapply IH $$ Hperm Hp [Hpin Hto'] HΦ [$] [$] [$] [$] [$]
      iexists _
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlb'
      iexact Hto'
    rw [decide_eq_false (show e ≠ W64 4 from he4)]
    try wp_auto
    wp_apply os.modelErrno.wp_proof
    try wp_auto
    wp_apply modelPathError_osErr (errReadable (GF := GF) (hG := hG)) _ _ e he0 $$ Hsys as %pe #Hok
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hp Hperm
    iexists _
    isplitl [Hpin]
    · iexact Hpin
    isplitl []
    · iexact Hlb'
    isplitl [Hto']
    · iexact Hto'
    iright
    isplitr
    · ipureintro; exact ⟨(fun h => by cases h), rfl⟩
    iapply (EtcdGrove.errReadableOrNil_of _) $$ Hok

/-- See the file header: `os.WriteFile(sd/.touch, "", perm)`. -/
theorem os.WriteFile.wp_proofSnapTouch (wp_Close : os.File.Close.specErr errReadable (GF := GF) (hG := hG)) (sd : GoString)
    (sl : GoSlice) (dqs : DFrac) (perm : w32) (N : Namespace) (P : Ino → NamesH → IProp GF)
    (hP : PinOpenLaw N sd P) (J : Ino) (h : NamesH) (R : Roots) (dq : DFrac) (qc : Qp)
    (hpm : perm &&& W32 0o600 = W32 0o600) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R sd dq J ∗
        osCallPerm (callKey R sd) qc ∗ P J h ∗ osLogLb h.next ∗ touchOwn h ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (App (App (Val (@! os.WriteFile)) (Val #(child sd go!".touch"))) (Val #sl)) (Val #perm))
    {{ (err : GoInterface), RET #err; errReadableOrNil err ∗ osPathS R sd dq J ∗ osCallPerm (callKey R sd) qc ∗
        ∃ hc, P J hc ∗ osLogLb hc.next ∗ touchOwn hc ∗
          ⌜err = interface.nil → ∃ i, hc.cur !! go!".touch" = some (.file i)⌝ }} := by
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, Hpin, #Hlb, Hto, Hsl⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply os.OpenFile.wp_proofSnapTouch sd (W64 1 ||| W64 64 ||| W64 512) perm N P hP J h R dq qc
      (by simp only [OpenFlagsOk, O_CREAT, O_TRUNC, O_CLOEXEC]; decide) (by decide) (by decide) hpm
      $$ [Hp Hperm Hpin Hto] as %f %err ⟨Hp, Hperm, %hc, Hpin, #Hlbc, Hto, Hr⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  icases Hr with (⟨%fd, %i, ⟨%herr, %hfd, %hci⟩, Hf, Ho, Hfd⟩ | ⟨%herr, #Hfe⟩)
  · subst herr
    wp_auto
    wp_apply os.File.Write.wp_emptyK f fd (child sd go!".touch") (DFrac.own 1) sl dqs (W64 0) hfd
      $$ [Hf Ho Hsl] as %n %e ⟨-, Hf, Ho, Hsl, -, #Hek⟩
    · iframe; try iframe #
    ihave #He := errReadableOrNil_osErrKnown e $$ [Hsys Hek]
    · iframe #
    wp_apply wp_Close f fd (child sd go!".touch") _ $$ [Hf Hfd] as %e1 ⟨-, -, #He1'⟩
    · iframe; isplitr; iassumption; iapply lockToks_unlocked <;> rfl
    ihave #He1 := errReadableOrNil_errOrNil e1 $$ He1'
    cases e1 <;> cases e <;> wp_auto <;>
      (iapply HΦ; isplitr; (· first | iexact He | iexact He1 | iapply errReadableOrNil_nil);
       iframe Hp Hperm; iexists hc; isplitl [Hpin]; (· iexact Hpin); isplitl []; (· iexact Hlbc);
       isplitl [Hto]; (· iexact Hto); ipureintro; intro _; exact ⟨i, hci⟩)
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok e =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      iframe Hp Hperm
      iexists hc
      isplitl [Hpin]
      · iexact Hpin
      isplitl []
      · iexact Hlbc
      isplitl [Hto]
      · iexact Hto
      ipureintro; intro h; cases h

end proof

end snapSteps
end EtcdGrove
end Perennial

end
