/-
**The `os.File`-reader bridge** (W3/W5 of `notes/wal-fsext-plan.md`, branch `wal-read5`): a
`*fileutil.fileReader{f}` (what `openWALFiles` makes of each segment it opens), with the stream
state `walFileS f fd name fl g` (`ReadDefs.lean`: the file, the fd, its offset, the program's halves
of the segment `g`'s `OsMeta` and bytes), satisfies the decoder's file contract `decFile`
(`DecDefs.lean`) for the segment's bytes, given:
* the errors `IoE` the decoder may see hold of every `*PathError` (`Read`'s and `Stat`'s errors) once
  the file system can fail on an inode (`¬ FsNoErrIno`, which both calls witness: hNS H7 N1-e), and
  not of `io.EOF`; each such error comes with `errors.Is(_, io.EOF)`'s answer (`decRdE`, `decAns`) and
  `errors.Is(_, io.ErrUnexpectedEOF)`'s, `false` (`ioUeof`, `walPathErr_ueof`),
  from `errors.IsPathErrnoEof.spec` (a hypothesis, `Spec/errors/IsPathErrnoEof.lean`), and
  `io.EOF` with its own (`isEofAns eof eof`, from `isEofOk`);
* the segment at rest: its size its bytes' length (`g.om.size = |g.bs|`), and the bound of `decFile`;
* the fd readable, of the segment's inode, non-negative;
* `os.File.Stat`'s, `fileStat.Size`'s and `fileStat.Name`'s specs (the last a hypothesis the model
  cannot discharge: `Spec/os/fileStat__Name.lean`).
`Read` is `os.File.Read.wp_proofEof` (`Proof/os/ReadEof.lean`): what it delivers is the bytes
from the offset on, and `io.EOF` comes only at the end.
-/
module

public import Proof.errors.OsErr
public import Proof.errors.ErrReadable
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadDefs
public import Proof.os.ReadEof
public import Spec.os.File__Stat
public import Spec.os.fileStat__Size
public import Spec.os.fileStat__Name
public import Spec.errors.IsPathErrnoEof
public import Spec.errors.IsPathErrnoTerm
public import Proof.errors.ErrTree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [bufio_sem : _root_.Perennial.bufio.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

theorem os.ownFileStat_persist (fs : Loc) (sz : w64) :
    os.ownFileStat (GF := GF) fs sz ⊢ □ os.ownFileStat (GF := GF) fs sz := by
  unfold os.ownFileStat
  iintro ⟨#H1, ⟨%m, #H2⟩, %nm, #H3⟩
  imodintro
  iframe H1
  isplitl []
  · iexists m; iexact H2
  iexists nm
  iexact H3

/-- **`errors.Is(err, io.EOF)` on the `os` models' `*PathError`s** answers `false`, which is
`err == io.EOF`'s answer when `IoE` holds of the `*PathError`s and not of `io.EOF`. -/
theorem walPathErr_ans (wp_IsEof : errors.IsPathErrnoEof.spec (GF := GF) (hG := hG))
    (IoE : GoInterface → Prop)
    (hIo : ¬ FsNoErrIno → ∀ pe : Loc, IoE (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe))
    (hw : ¬ FsNoErrIno) (err eof : GoInterface) (hIoEof : ¬ IoE eof) (e : w64) (he : e ≠ 0) :
    isPkgInit (PROP := IProp GF) pkg_id.os ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
      os.errnoPathErr (GF := GF) err e ⊢ isEofAns err eof := by
  iintro ⟨#Hos, #Heof, #Hep⟩
  ihave #Heof2 : (globalAddr _root_.Perennial.io.EOF ↦□ eof ∨
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ eof : IProp GF) $$ []
  · ileft; iexact Heof
  ihave #Hq := wp_IsEof err eof e he $$ Hos Heof2 Hep
  ihave #Hep2 := Hep
  iunfold os.errnoPathErr at Hep2
  icases Hep2 with ⟨%pe, %op, %path, %hpe, -⟩
  have hne : err ≠ eof := by
    intro h; exact hIoEof (h ▸ hpe ▸ hIo hw pe)
  unfold isEofAns
  imodintro
  imodintro
  iintro %Φ - HΦ
  wp_apply Hq as %b %hb
  subst hb
  rw [show false = decide (err = eof) from (decide_eq_false hne).symm]
  iapply HΦ
  ipureintro
  rfl

/-- **`errors.Is(err, io.ErrUnexpectedEOF)` on the `os` models' `*PathError`s** answers `false`, and
`errors.Is(err, _)` returns on every pointer target (`notUeof`); a program can read them. -/
theorem walPathErr_ueof (wp_IsEof : errors.IsPathErrnoEof.spec (GF := GF) (hG := hG))
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG))
    (err : GoInterface) (e : w64) (he : e ≠ 0) :
    isPkgInit (PROP := IProp GF) pkg_id.os ∗ os.errnoPathErr (GF := GF) err e ⊢ notUeof err ∗ errReadable err := by
  iintro ⟨#Hos, #Hep⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  isplitl
  rotate_left
  · iapply (errnoPathErr_osErr errReadable err e he) $$ Hsys Hep
  unfold notUeof
  isplitl []
  rotate_left
  · ihave #Herrs : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
    · iPkgInit
    ihave #Ht := (wp_Term err e he) $$ Hos Hep
    iapply (errIsTerm_of_tree err) $$ Herrs Ht
  imodintro
  iintro %ueof #Hu
  ihave #Hu2 : (globalAddr _root_.Perennial.io.EOF ↦□ ueof ∨
      globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof : IProp GF) $$ []
  · iright; iexact Hu
  ihave #Hq := wp_IsEof err ueof e he $$ Hos Hu2 Hep
  iexact Hq

/-- `io.EOF`'s own answer, and `io.EOF` is no I/O error (`isEofOk`). -/
theorem isEofOk_eof (IoE : GoInterface → Prop) (eof ueof : GoInterface) :
    isEofOk IoE eof ueof ⊢ isEofAns (GF := GF) eof eof ∗ ⌜¬ IoE eof⌝ := by
  unfold isEofOk isEofAns
  iintro ⟨%hne, #H⟩
  ihave #H2 := H $$ %eof %(Or.inr (Or.inl rfl))
  isplitl []
  · imodintro; iexact H2
  · ipureintro; exact hne.2.1

/-- The decoder's file of a segment `g` read through the `*fileReader` at `rl`. -/
def walDecFile (rl f : Loc) (fd : w64) (name : GoString) (fl : OsFd) (g : SegG) : DecFile GF :=
  ⟨⟨go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.fileReader.ty, #rl⟩,
    g.bs.map Prod.fst, walFileS f fd name fl g⟩

/-- See the file header. -/
theorem walDecFile_ok
    (wp_Stat : os.File.Stat.spec (GF := GF) (hG := hG))
    (wp_Size : os.fileStat.Size.spec (GF := GF) (hG := hG))
    (wp_Name : os.fileStat.Name.spec (GF := GF) (hG := hG))
    (wp_IsEof : errors.IsPathErrnoEof.spec (GF := GF) (hG := hG))
    (wp_Term : errors.IsPathErrnoTerm.spec (GF := GF) (hG := hG))
    (IoE : GoInterface → Prop)
    (hIo : ¬ FsNoErrIno → ∀ pe : Loc, IoE (interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe))
    (eof : GoInterface) (hIoEof : ¬ IoE eof) (rl f : Loc) (fd : w64) (name : GoString) (fl : OsFd) (g : SegG)
    (hfd : 0 ≤ fd.toInt) (hino : fl.ino = g.ino) (hrd : fl.readable = true)
    (hsz : g.om.size = g.bs.length) (hlen : g.bs.length + 2 ^ 12 < 2 ^ 62) :
    osInv (GF := GF) ∗ globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
      isPkgInit (PROP := IProp GF) pkg_id.os ∗ isEofAns (GF := GF) eof eof ∗
      rl ↦□ go_etcd_io.etcd.client.pkg.v3.fileutil.fileReader.mk f ⊢
      decFile IoE eof (walDecFile rl f fd name fl g) := by
  iintro ⟨#Hinv, #Heof, #Hos, #Heofa, #Hrl⟩
  iunfold decFile
  simp only [walDecFile]
  isplitr
  · iunfold io.readerStream
    imodintro
    iintro %r %p %xs
    imodintro
    iintro %Φ ⟨%Hrx, HS, Hp⟩ HΦ
    iunfold walFileS at HS
    icases HS with ⟨⟨%Hpre, %Hfdn⟩, Hf, Hfd, Hlks, Ho, Hm, Hbs⟩
    ihave #Hrl2 := Hrl
    iStructNamed Hrl2
    wp_method_call
    wp_call
    try wp_auto
    rw [← hino]
    have hrl : r.length ≤ g.bs.length := by
      have := Hpre.length_le; simp only [List.length_map] at this; exact this
    have hor : (W64 (r.length : Int)).toNat = r.length := by
      simp only [BitVec.toNat_ofInt]; omega
    have hoi : (W64 (r.length : Int)).toInt = r.length := by
      rw [BitVec.toInt_eq_toNat_cond, hor]; split <;> omega
    wp_apply os.File.Read.wp_proofEof f fd name (DFrac.own 1) p xs (W64 (r.length : Int)) (DFrac.own 1)
        (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) fl g.om g.bs eof hfd hrd
        (by rw [hoi]; omega) hsz.symm (by rw [hoi]; omega)
      $$ [Hf Hfd Hm Hbs Ho Hp] as %n %err ⟨Hf, Hfd, Hm, Hbs, %k, %Hk, Hp, Ho, Hcase⟩
    · iframe; isplitl [] <;> iassumption
    rw [hor] at Hk; rw [hor]
    obtain ⟨hn, hkx, hkb⟩ := Hk
    subst hn
    have hyl : (((g.bs.map Prod.fst).drop r.length).take k).length = k := by
      simp only [List.length_take, List.length_drop, List.length_map]; omega
    have hrys : r ++ ((g.bs.map Prod.fst).drop r.length).take k = (g.bs.map Prod.fst).take (r.length + k) := by
      rw [List.take_add, ← List.prefix_iff_eq_take.1 Hpre]
    have hoff : W64 (r.length : Int) + W64 (k : Int) =
        W64 ((r ++ ((g.bs.map Prod.fst).drop r.length).take k).length : Int) := by
      rw [List.length_append, hyl]; push_cast; word
    have hpure : sint.Z (W64 (k : Int)) = (k : Int) := by
      simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega
    ihave ⟨%Hc, #Hans⟩ : ⌜err = GoInterface.nil ∨ (k = 0 ∧ g.bs.length ≤ r.length ∧ err = eof) ∨
        (∃ pe : Loc, err = interface.mkOk (go.GoType.PointerType io.fs.PathError.ty) #pe ∧ ¬ FsNoErrIno)⌝ ∗
        (⌜err = GoInterface.nil⌝ ∨ (isEofAns err eof ∗ ioUeof IoE err)) $$ [Hcase]
    · icases Hcase with (%h | %h | ⟨%hkw, %pe, %hpe, -, %e, %he, #Hep⟩)
      · isplitl []
        · ipureintro; exact .inl h.1
        ileft; ipureintro; exact h.1
      · isplitl []
        · ipureintro; exact .inr (.inl ⟨h.1, h.2.2.1, h.2.2.2⟩)
        iright; rw [h.2.2.2]; iframe Heofa
        iunfold ioUeof; ileft; ipureintro; exact .inr hIoEof
      · isplitl []
        · ipureintro; exact .inr (.inr ⟨pe, hpe, hkw.2⟩)
        iright
        isplitl []
        · iapply walPathErr_ans wp_IsEof IoE hIo hkw.2 err eof hIoEof e he
          iframe Hos Heof Hep
        iunfold ioUeof; iright
        iapply walPathErr_ueof wp_IsEof wp_Term err e he
        iframe Hos Hep
    iapply HΦ
    iexists ((g.bs.map Prod.fst).drop r.length).take k
    rw [hyl, hoff]
    iframe Hp
    isplitr
    · ipureintro
      exact ⟨hpure, hkx⟩
    isplitl []
    · iunfold io.errAt
      isplitr
      rotate_left
      · -- the error is well-typed: `nil`, `io.EOF`'s `*errorString` or a `*PathError`
        ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
        · iPkgInit
        ihave Hi := _root_.Perennial.io.isInit_access $$ Hio
        icases Hi with ⟨-, -, -, -, #HE, -⟩
        iunfold errors.newVar at HE
        icases HE with ⟨%xe, #HE, -⟩
        icombine Heof HE gives %heq
        ipureintro
        rcases Hc with h | ⟨-, -, rfl⟩ | ⟨pe, rfl, -⟩
        · rw [h]; exact _root_.Perennial.io.ptrTyped_nil
        · rw [heq]; intro ii T h _; cases h; exact ⟨xe, rfl⟩
        · intro ii T h _; cases h; exact ⟨pe, rfl⟩
      by_cases hne : err = GoInterface.nil
      · ileft; ipureintro; exact hne
      iright
      imodintro
      iunfold decRdE
      isplitl []
      · ipureintro
        rcases Hc with h | ⟨rfl, hle, rfl⟩ | ⟨pe, rfl, hw⟩
        · exact absurd h hne
        · left
          refine ⟨?_, rfl⟩
          simp only [List.take_zero, List.append_nil]
          exact Hpre.eq_of_length (by simp only [List.length_map]; omega)
        · right
          exact hIo hw pe
      icases Hans with (%h | #Ha)
      · exact absurd h hne
      · iexact Ha
    iunfold walFileS
    rw [← hino]
    iframe
    ipureintro
    rw [hrys]; exact ⟨List.take_prefix _ _, Hfdn⟩
  isplitr
  · imodintro
    iintro %r HS
    iunfold walFileS at HS
    icases HS with ⟨%Hpre, -⟩
    ipureintro; exact Hpre.1
  isplitr
  · imodintro
    iintro %r
    imodintro
    iintro %Φ HS HΦ
    iunfold walFileS at HS
    icases HS with ⟨%Hpre, Hf, Hfd, Hlks, Ho, Hm, Hbs⟩
    ihave #Hrl2 := Hrl
    iStructNamed Hrl2
    wp_method_call
    wp_call
    try wp_auto
    rw [← hino]
    wp_apply wp_Stat f fd name (DFrac.own 1) (DFrac.own 1) (DFrac.own (1 : Qp).half) fl g.om
      $$ [Hf Hfd Hm] as %fi %err ⟨Hf, Hfd, Hm, Hres, -, #Hep⟩
    · iframe; iexact Hinv
    try wp_auto
    iapply HΦ
    isplitl [Hf Hfd Hlks Ho Hm Hbs]
    · iunfold walFileS; rw [← hino]; iframe; ipureintro; exact Hpre
    icases Hres with (⟨%fs, %Hok, Hfs⟩ | %Herr)
    · obtain ⟨rfl, rfl⟩ := Hok
      ihave #Hfs := os.ownFileStat_persist fs _ $$ Hfs
      isplitr
      · ipureintro; intro h; exact absurd rfl h
      isplitl []
      · iunfold decAns; ileft; ipureintro; rfl
      isplitl []
      · iunfold ioUeof; ileft; ipureintro; exact .inl rfl
      iintro -
      iunfold fileInfoOk
      iexists _
      isplitr
      · ipureintro; rfl
      isplitr
      · imodintro
        iintro %Φ'
        imodintro
        iintro - HΦ'
        wp_apply wp_Size $$ Hfs as -
        rw [hsz, ← List.length_map (f := Prod.fst)]
        iapply HΦ'
        ipureintro; trivial
      · imodintro
        iintro %Φ'
        imodintro
        iintro - HΦ'
        wp_apply wp_Name $$ Hfs as %s -
        iapply HΦ'
        ipureintro; trivial
    · obtain ⟨hne, rfl, hw⟩ := Herr
      icases Hep with (%h | ⟨%e, %he, #Hep⟩)
      · exact absurd h hne
      ihave #Hep2 := Hep
      iunfold os.errnoPathErr at Hep2
      icases Hep2 with ⟨%pe, %op, %path, %hpe, -⟩
      isplitr
      · ipureintro
        intro _
        rw [hpe]; exact hIo hw pe
      isplitl []
      · iunfold decAns
        iright
        iapply walPathErr_ans wp_IsEof IoE hIo hw err eof hIoEof e he
        iframe Hos Heof Hep
      isplitl []
      · iunfold ioUeof; iright
        iapply walPathErr_ueof wp_IsEof wp_Term err e he
        iframe Hos Hep
      iintro %h
      exact absurd h hne
  ipureintro
  refine ⟨?_, by simp only [List.length_map]; exact hlen⟩
  intro h
  injection h with h
  unfold go_etcd_io.etcd.client.pkg.v3.fileutil.fileReader.ty _root_.Perennial.bufio.Reader.ty at h
  injection h with h
  revert h; decide

end bridge

end WalFs
end EtcdGrove
end Perennial
