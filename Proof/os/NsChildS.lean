/-
`os`'s directory calls in the tree's shared mode (`NsS.lean`) with the error they return made
explicit (`os.errnoPathErr err e`: a `*PathError` of the errno `e`), and their `ENOENT`-free forms
(the semantics' `ENOENT` rule, `GooseLang/Ext/Fs/Impl.lean`, 2026-11-14, pending review):
`OpenFile`/`Open` read-only of the directory `d/b` through a fraction of a claim of `d`'s directory
holding it (`wp_proofDirChildS`), `(*File).Readdirnames(-1)` of its fd with the same claim
(`wp_proofDirChildS`), and `Open` of a name holding nothing (`wp_proofAbsentErrS`). What `wal.Exist` needs to
tell a missing WAL directory from a present one (`errors.Is(err, os.ErrNotExist)`,
`Spec/go_etcd_io/etcd/server/v3/storage/wal/ExistCallees.lean`). Lean-first.
-/
module

public import Proof.os.IgnoringEINTR
public import Proof.os.NsAbsentS

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

namespace EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions] [go.BasicIntoValInj]

/-- `os.OpenFile(d/b, O_RDONLY, perm)` of the directory `J` that `d/b` holds (a fraction of a claim
on names of `d`'s directory containing `b`): a shared directory fd on `J`, or a `*PathError` of an
errno other than `ENOENT`. -/
theorem os.OpenFile.wp_proofDirChildS (d b : GoString) (perm : w32) (R : Roots) (jp J : Ino)
    (Np : NameSet) (dq dqn : DFrac) (hp : NamesH) (qc : Qp) (hb : NameOk b) (hNp : Np.Mem b)
    (hJ : hp.cur !! b = some (.dir J)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq jp ∗ osNames jp Np dqn hp ∗
        osCallPerm (callKey R d) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #(W64 0))) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq jp ∗
        osNames jp Np dqn hp ∗ osCallPerm (callKey R d) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd (child d b) (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗ osDirFdS fd J .idle) ∨
         (∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT ∧ f = null⌝ ∗ os.errnoPathErr err e)) }} := by

  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  imod osLogLb_0 with #Hlb
  wp_create_perm_lit
  wp_for_bind
  iloeb as IH generalizing Hperm Hp Hn HΦ
  wp_for_step
  icases osCallPerm_child R d b _ _ _ $$ Hp Hperm with ⟨Hp, Hperm⟩
  try wp_auto
  wp_open_stub
  wp_apply wp_osCallBeginS R _ qc 0 CoPset.subseteq_top CoPset.subseteq_top
    $$ Hos Hsi Hperm Hlb as %t %s0 %hs Hk Hls
  iclear Hls
  rw [show (W64 0 ||| W64 524288) = flRO from by decide]
  (try wp_auto)
  -- PORT: which stub? (OpenDirChildS)
  wp_apply wp_osOpenDirChildS R d b jp J Np dq dqn hp t s0 qc hb hNp hJ CoPset.subseteq_top
    CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk as %fd %e %hres Hperm Hp Hn Hfd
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
    have hne : e ≠ ENOENT := by
      rcases hres with ⟨h0, -⟩ | ⟨-, h1, -⟩
      · exact absurd h0 he0
      · exact h1
    rw [decide_eq_false he0]
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      try rw [os.file_ty_eq]
      try rw [os.File_ty_eq]
      wp_for_post
      inext
      iapply IH $$ Hperm Hp Hn HΦ [$] [$] [$] [$] [$]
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
      ipureintro; exact ⟨he0, hne, rfl⟩

/-- `os.Open(d/b)` of the directory `J` that `d/b` holds: `OpenFile(d/b, O_RDONLY, 0)`. -/
theorem os.Open.wp_proofDirChildS (d b : GoString) (R : Roots) (jp J : Ino) (Np : NameSet)
    (dq dqn : DFrac) (hp : NamesH) (qc : Qp) (hb : NameOk b) (hNp : Np.Mem b)
    (hJ : hp.cur !! b = some (.dir J)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.os ∗ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq jp ∗ osNames jp Np dqn hp ∗
        osCallPerm (callKey R d) qc }}
      (App (Val (@! os.Open)) (Val #(child d b)))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq jp ∗
        osNames jp Np dqn hp ∗ osCallPerm (callKey R d) qc ∗
        ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd (child d b) (DFrac.own 1) ∗
            os.ownOff f (W64 0) ∗ osDirFdS fd J .idle) ∨
         (∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT ∧ f = null⌝ ∗ os.errnoPathErr err e)) }} := by

  wp_start as ⟨#Hinv, #Hsi, Hp, Hn, Hperm⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  try wp_auto
  wp_apply os.OpenFile.wp_proofDirChildS d b (W32 0) R jp J Np dq dqn hp qc hb hNp hJ
    $$ [Hinv Hsi Hp Hn Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iexact Hr

/-- `os.OpenFile(d/b, flag, perm)`, `flag` without `O_CREAT` and `O_TRUNC`, of a name holding
nothing: a `*PathError` of a nonzero errno (`OpenFile.wp_absentS` with the error made explicit). -/
theorem os.OpenFile.wp_proofAbsentErrS (d b : GoString) (flag : w64) (perm : w32) (R : Roots) (j : Ino)
    (N : NameSet) (dq dqn : DFrac) (h : NamesH) (qc : Qp)
    (hfl : OpenFlagsOk (flag ||| W64 0x80000).toNat)
    (hcr : (flag ||| W64 0x80000).toNat / O_CREAT % 2 = 0)
    (htr : (flag ||| W64 0x80000).toNat / O_TRUNC % 2 = 0) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (App (App (Val (@! os.OpenFile)) (Val #(child d b))) (Val #flag)) (Val #perm))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osNames j N dqn h ∗
        osCallPerm (callKey R d) qc ∗ ∃ e : w64, ⌜e ≠ 0 ∧ f = null⌝ ∗ os.errnoPathErr err e }} := by
  wp_start as ⟨#Hos, #Hsi, Hp, Hn, Hperm⟩
  wp_create_perm (os.CreatePermOk_of_noCreat perm hcr)
  generalize hfl' : flag ||| W64 0x80000 = fl at hfl hcr htr ⊢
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
  wp_apply +noauto wp_osOpenAbsentS R d b j N dq dqn h t s0 qc fl hfl hcr htr hb hN hi
    CoPset.subseteq_top CoPset.subseteq_top $$ Hos Hsi Hp Hn Hk
    as %e %he0 Hperm Hp Hn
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
  wp_for_post
  iapply HΦ
  iframe
  iexists e
  iframe Herr
  ipureintro; exact ⟨he0, rfl⟩

/-- `os.Open(d/b)` of a name holding nothing: a `*PathError` of a nonzero errno. -/
theorem os.Open.wp_proofAbsentErrS (d b : GoString) (R : Roots) (j : Ino) (N : NameSet)
    (dq dqn : DFrac) (h : NamesH) (qc : Qp) (hb : NameOk b) (hN : N.Mem b)
    (hi : h.cur !! b = none) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N dqn h ∗ osCallPerm (callKey R d) qc }}
      (App (Val (@! os.Open)) (Val #(child d b)))
    {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R d dq j ∗ osNames j N dqn h ∗
        osCallPerm (callKey R d) qc ∗ ∃ e : w64, ⌜e ≠ 0 ∧ f = null⌝ ∗ os.errnoPathErr err e }} := by
  wp_start as ⟨#Hinv, #Hsi, Hp, Hn, Hperm⟩
  try wp_auto
  have e : W64 0 ||| W64 0x80000 = flRO := by decide
  wp_apply os.OpenFile.wp_proofAbsentErrS d b (W64 0) (W32 0) R j N dq dqn h qc
    (by rw [e]; exact flRO_ok) (by rw [e]; decide) (by rw [e]; decide) hb hN hi
    $$ [Hinv Hsi Hp Hn Hperm] as %f %err Hr
  · iframe; (repeat' isplitl []) <;> iassumption
  iapply HΦ
  iexact Hr

/-- `File.Readdirnames.wp_proofDirS` of the fd of the directory `j` that `d/b` holds (with a fraction of a
claim on names of `d`'s directory containing `b`): an error is a `*PathError` of an errno other than
`ENOENT`. With a fraction of a claim
on names `N` of its directory: every name returned is valid; a name of `N` is returned iff it is
there, at most once; or an error. -/
theorem os.File.Readdirnames.wp_proofDirChildS (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac)
    (R : Roots) (j : Ino) (N : NameSet) (dq : DFrac) (h : NamesH) (n : w64) (hn : sint.Z n ≤ 0)
    (d b : GoString) (jp : Ino) (Np : NameSet) (dqp dqn : DFrac) (hp : NamesH) (hb : NameOk b)
    (hNp : Np.Mem b) (hJ : hp.cur !! b = some (.dir j)) :
    {{ osInv (GF := GF) ∗ osSharedInv R ∗ os.ownFile (GF := GF) f fd name dqf ∗
        os.ownOff (GF := GF) f (W64 0) ∗ osDirFdS fd j .idle ∗ osNames j N dq h ∗ osPathS R d dqp jp ∗ osNames jp Np dqn hp }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Readdirnames")) (Val #n))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); os.ownFile f fd name dqf ∗
        osNames j N dq h ∗ osPathS R d dqp jp ∗ osNames jp Np dqn hp ∗
        ((∃ names : List GoString, ⌜err = interface.nil ∧ (∀ b ∈ names, NameOk b) ∧
              (∀ b, N.Mem b → ((h.cur !! b).isSome ↔ b ∈ names)) ∧
              (∀ b, N.Mem b → names.count b ≤ 1) ∧ names.length ≤ 2 ^ 44⌝ ∗ sl ↦* names ∗
            osDirFdS fd j .done) ∨
         ((∃ e : w64, ⌜e ≠ 0 ∧ e ≠ ENOENT⌝ ∗ os.errnoPathErr err e) ∗
            ∃ r0 rs, osDirFdS fd j (.reading N r0 rs))) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, #Hsi, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Hoff⟩, Hosfd, Hcl, Hpp, Hnp⟩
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
  ihave Hp : ⌜(fresh = true → rs = []) ∧ (fresh = false → h.next ≤ r0) ∧
      (∀ b ∈ rs, NameOk b ∧ (N.Mem b → (h.cur !! b).isSome)) ∧
      (∀ b, N.Mem b → rs.count b ≤ 1) ∧ rs.length ≤ 2 ^ 44⌝ $$ []
  · ipureintro; subst hrs hfresh; simp
  clear hfresh hrs hsl0
  wp_for_bind
  iloeb as IH generalizing %fresh %rs %r0 %sl0 Hp Hosfd Hsl Hcap Hcl Hpp Hnp
  wp_for_step
  icases Hp with %Hp
  obtain ⟨hfr, hr0, hin, hcnt, hlen⟩ := Hp
  try wp_auto
  wp_stub os.fsDirReadNext.impl
  wp_apply wp_osDirReadNextChildS R fd d b jp j Np dqp dqn hp N r0 rs fresh dq h hb hNp hJ hfr hr0
    CoPset.subseteq_top CoPset.subseteq_top $$ Hinv Hsi Hosfd Hcl Hpp Hnp
    as %v Hcl Hpp Hnp ⟨%r0', %hr1, %hr2, Hv⟩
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
    iapply IH $$ %false %(b :: rs) %r0' %sl' [] [Hosfd] [Hsl] Hcap Hcl Hpp Hnp HΦ Hfd [$] [$] [$] [$]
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
  · obtain ⟨he, hne, rfl, -⟩ := hv
    try wp_auto
    by_cases he4 : e = W64 4
    · rw [decide_eq_true he4]
      try wp_auto
      wp_for_post
      inext
      iapply IH $$ %false %rs %r0' %sl0 [] [Hosfd] Hsl Hcap Hcl Hpp Hnp HΦ Hfd [$] [$] [$] [$]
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
      · iexists e; iframe Herr; ipureintro; exact ⟨he, hne⟩
      iexists r0', rs
      iexact Hosfd

end proof

end EtcdGrove
end Perennial

end
