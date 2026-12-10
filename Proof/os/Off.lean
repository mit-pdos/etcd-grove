/-
Specs of `os`'s trusted models of the file offset (`TrustedCode/os.lean`'s `Seek`, `Write`,
`Read`, over the `off` field of the trusted `file`): `os.ownOff f o` owns the offset of the `*File`
`f`, `o`. Lean-first (no Rocq counterpart).
-/
module

public import Proof.os.ForLoeb
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.Base
public import Proof.os.ErrnoPathErr
public import Proof.errors.ErrKnown
public import Spec.os.File__WriteAt
public import Proof.os.PwStep
public import GooseLang.Ext.Fs.NoIoErrSpecs
public import GooseLang.Ext.Fs.Specs
public import GooseLang.Ext.Fs.FstatAny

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
variable [os.Assumptions]

/-- The offset of the `*File` `f` is `o` (its `file`'s `off` field, whole). -/
def os.ownOff (f : Loc) (o : w64) : IProp GF :=
  iprop(∃ inner : Loc, f ↦□ (os.File.mk inner) ∗ structFieldRef os.file go!"off" inner ↦ o)

/-- `f.Seek(off, io.SeekStart)` on an open fd, `0 ≤ off`, at most ext4's maximum (`seekMax`): the
offset becomes `off`. -/
theorem os.File.Seek.wp_start (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o off : w64)
    (hfd : 0 ≤ fd.toInt) (h0 : 0 ≤ off.toInt) (hmax : off.toInt ≤ 0xffffffff000) :
    {{ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #off))
        (Val #(W64 0)))
    {{ RET (PairV #off #GoInterface.nil); os.ownFile f fd name dqf ∗ os.ownOff f off }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  icombine Hf Hf' gives %hin
  cases hin
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have hfd' : ¬ sint.Z fd < sint.Z (W64 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd
  rw [decide_eq_false hfd']
  try wp_auto
  try rw [show (zero_val w64 : w64) + off = off from BitVec.zero_add off]
  have hz : sint.Z (W64 0) = 0 := rfl
  have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
  try rw [decide_eq_false (show ¬ sint.Z off < sint.Z (W64 0) by simp only [sint.Z] at *; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z off by
    rw [hm]; simp only [sint.Z]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 0) by rw [hm, hz]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z off by
    rw [hm]; simp only [sint.Z]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z off by
    rw [show sint.Z (W64 0xffffffff000) = 0xffffffff000 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  iapply HΦ
  isplitl [Hfd]
  · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  · iexists inner; iframe; iassumption

/-- `f.Seek(0, io.SeekCurrent)` on an open fd, the offset `0 ≤ o`, at most ext4's maximum: `o`,
unchanged. -/
theorem os.File.Seek.wp_cur (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o : w64)
    (hfd : 0 ≤ fd.toInt) (h0 : 0 ≤ o.toInt) (hmax : o.toInt ≤ 0xffffffff000) :
    {{ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 1)))
    {{ RET (PairV #o #GoInterface.nil); os.ownFile f fd name dqf ∗ os.ownOff f o }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  icombine Hf Hf' gives %hin
  cases hin
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have hfd' : ¬ sint.Z fd < sint.Z (W64 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd
  rw [decide_eq_false hfd']
  try wp_auto
  have hz : sint.Z (W64 0) = 0 := rfl
  have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
  try rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by simp only [sint.Z] at *; omega)]
  try wp_auto
  try rw [show o + W64 0 = o from BitVec.add_zero o]
  try rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by simp only [sint.Z] at *; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z o by
    rw [hm]; simp only [sint.Z]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z o by
    rw [hm]; simp only [sint.Z]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 0) by rw [hm, hz]; omega)]
  try wp_auto
  try rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z o by
    rw [show sint.Z (W64 0xffffffff000) = 0xffffffff000 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  iapply HΦ
  isplitl [Hfd]
  · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  · iexists inner; iframe; iassumption

/-- `f.Seek(0, io.SeekEnd)` on an open fd of a file of size at most ext4's maximum, with a fraction
of its `OsMeta`: the size, the offset set to it; or an error, the offset unchanged, only when the file
system can fail on an inode (`¬ FsNoErrIno`: the model's `lseek(SEEK_END)` fails only by its `fstat`). -/
theorem os.File.Seek.wp_end (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (o : w64)
    (dq dqm : DFrac) (d : OsFd) (m : OsMeta) (hfd : 0 ≤ fd.toInt) (hsz : m.size ≤ 0xffffffff000) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m }}
      (App (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Seek")) (Val #(W64 0)))
        (Val #(W64 2)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); os.ownFile f fd name dqf ∗
        osFd fd dq d ∗ osMeta d.ino dqm m ∗
        ((⌜n = W64 m.size ∧ err = interface.nil⌝ ∗ os.ownOff f (W64 m.size)) ∨
         (⌜err ≠ interface.nil⌝ ∗ os.ownOff f o ∗ EtcdGrove.osErrKnown err ∗ ⌜¬ FsNoErrIno⌝)) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩, Hosfd, Hm⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  icombine Hf Hf' gives %hin
  cases hin
  ihave #Hf2 := Hf
  iStructNamed Hf2
  try wp_auto
  have hfd' : ¬ sint.Z fd < sint.Z (W64 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd
  rw [decide_eq_false hfd']
  try wp_auto
  try wp_auto
  wp_stub os.fsFdKind.impl
  wp_apply wp_osFdKind fd dq d CoPset.subseteq_top $$ Hinv Hosfd as Hosfd
  try wp_auto
  try rw [show decide ((W64 0 : w64) = W64 0) = true from decide_eq_true rfl]
  try simp only [Bool.not_true]
  try wp_auto
  wp_stub os.fsFstat.impl
  wp_apply wp_osFstatW fd dq dqm d m CoPset.subseteq_top $$ Hinv Hosfd Hm as %sz %e %hr Hosfd Hm
  rcases hr with ⟨rfl, rfl⟩ | ⟨he, rfl, hne⟩
  · rw [show decide ((0 : w64) = W64 0) = true from decide_eq_true rfl]
    simp only [Bool.not_true]
    try wp_auto
    try rw [show W64 m.size + W64 0 = W64 m.size from BitVec.add_zero _]
    have hz : sint.Z (W64 0) = 0 := rfl
    have hm : sint.Z (W64 0x4000000000000000) = 2 ^ 62 := rfl
    have hs : sint.Z (W64 (m.size : Int)) = m.size := by
      show BitVec.toInt _ = _
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega
    try rw [decide_eq_false (show ¬ sint.Z (W64 (m.size : Int)) < sint.Z (W64 0) by rw [hs, hz]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
      rw [hm, hs]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 (m.size : Int)) by
      rw [hm, hs]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (W64 0) by rw [hm, hz]; omega)]
    try wp_auto
    try rw [decide_eq_false (show ¬ sint.Z (W64 0xffffffff000) < sint.Z (W64 (m.size : Int)) by
      rw [hs, show sint.Z (W64 0xffffffff000) = 0xffffffff000 from rfl]; omega)]
    try wp_auto
    iapply HΦ
    iframe Hosfd Hm
    isplitl [Hfd]
    · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    · ileft
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      iexists inner; iframe; iassumption
  · have he' : ¬ e = W64 0 := he
    simp only [decide_eq_false he', Bool.not_false]
    try wp_auto
    wp_apply os.wp_wrapErrno_errno _ inner name e $$ Hn as %pe #Hpe
    iapply HΦ
    iframe Hosfd Hm
    isplitl [Hfd]
    · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    · iright
      isplitr
      · iapply os.errnoPathErr_ne _ _ $$ Hpe
      isplitl [Ho]
      · iexists inner; iframe; iassumption
      isplitl []
      · iapply EtcdGrove.osErrKnown_pathErr _ _ he' $$ Hpe
      · ipureintro; exact hne

/-- `f.Write(b)` on an open fd at the offset `o` (`0 ≤ o ≤ size`, `o + len(b) < 2^62`), `b` of at
most `maxRW` bytes: the model's own `pwrite` loop at `o + nn` (`nn` the bytes the earlier attempts
wrote, `EINTR` retried), proved as `WriteAt`'s (`File__WriteAt.lean`). The file is as a write of the
first `j` bytes of `b` left it (`PwOut`, `pwPost`); on success `j = len(b)`, the result `len(b)` and
the offset past `b`; on an error the count `n` is the bytes the attempts before the failing one
wrote (`n ≤ j`, `n < len(b)`: the failing attempt may have landed more, which Go does not count),
and the offset is `o + n`. -/
theorem os.File.Write.wp_spec
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (o : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (h0 : 0 ≤ o.toInt) (hle : o.toNat ≤ m.size)
    (hn : 0 < data.length) (hn2 : data.length ≤ 0x40000000)
    (hxs : xs.length = min (o.toNat + data.length) m.size - o.toNat)
    (hmax : o.toInt + data.length < 2 ^ 62) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
        osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) xs ∗
        mcellsAny (GF := GF) m.maps o.toNat (o.toNat + data.length) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
        (∃ (j : Nat) (ys : List ByteG),
          ⌜j ≤ data.length ∧ os.PwOut m o.toNat data j xs ys ∧
            ((j = data.length ∧ n = W64 data.length ∧ err = interface.nil) ∨
             (err ≠ interface.nil ∧ n.toNat ≤ j ∧ n.toNat < data.length))⌝ ∗
          osMeta d.ino (DFrac.own 1) (pwPost m o.toNat data.length j) ∗
          osBytes d.ino o.toNat (DFrac.own 1) ys ∗
          mcellsAny m.maps o.toNat (o.toNat + data.length)) ∗
        ((⌜err = interface.nil⌝ ∗ os.ownOff f (o + W64 data.length)) ∨
         (⌜err ≠ interface.nil⌝ ∗ os.ownOff f (o + n))) }} := by
  have hgap := hle
  have hxl := hxs
  unfold os.ownOff
  wp_start as ⟨#Hinv, Hf, ⟨%inner, #Hfi, Ho⟩, Hsl, Hosfd, Hm, Hbs, Hc⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  ihave #Hf2 := Hfi
  iStructNamed Hf2
  icases ownSlice_len sl _ data $$ Hsl with %Hlen
  icases ownSlice_wf sl dqs data $$ Hsl with %Hwf
  iunfold os.ownFile at Hf
  icases Hf with ⟨%inner0, #Hf0, Hfd, #Hn, #Hn0b, #Hap0, #Hsys⟩
  icombine Hfi Hf0 gives %hin0
  cases hin0
  try wp_auto
  have hsl : sl.len = W64 data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2; word
  rw [decide_eq_false (show ¬ sint.Z fd < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd)]
  try wp_auto
  rw [decide_eq_false (show ¬ sl.len = W64 0 by
    rw [hsl]; intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofInt] at this; omega)]
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  have hsum : sint.Z (o + sl.len) = o.toInt + data.length := by
    rw [hsl]; simp only [sint.Z]; word
  rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (o + sl.len) by
    rw [hsum, show sint.Z (W64 0x4000000000000000) = 2 ^ 62 from rfl]; omega)]
  try wp_auto
  have h63 : o.toNat + data.length < 2 ^ 63 := by
    have := BitVec.toInt_eq_toNat_cond o; split at this <;> omega
  have hslz : sint.Z sl.len = data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  -- the loop: `WriteAt`'s (`os.File.WriteAt.wp_proofQ`), its invariant the file as a write of the
  -- first `j` bytes left it, `nn ≤ j` of them counted
  obtain ⟨nnv, hnnv⟩ : ∃ nnv : w64, nnv = W64 0 := ⟨_, rfl⟩
  ihave Hnnp : (nn_ptr ↦ nnv : IProp GF) $$ [nn]
  · rw [hnnv]; iexact nn
  obtain ⟨mj, hmj⟩ : ∃ mj, mj = m := ⟨_, rfl⟩
  ihave Hm := (show osMeta (GF := GF) d.ino (DFrac.own 1) m ⊢ osMeta d.ino (DFrac.own 1) mj by
    rw [hmj]) $$ Hm
  obtain ⟨ys, hy⟩ : ∃ ys, ys = xs := ⟨_, rfl⟩
  ihave Hbs := (show osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) xs ⊢
    osBytes d.ino o.toNat (DFrac.own 1) ys by rw [hy]) $$ Hbs
  generalize hj0 : (0 : Nat) = j
  have hj : j ≤ data.length := by omega
  have hnn : nnv.toNat ≤ j := by subst hnnv; rw [← hj0]; decide
  have hnl : nnv.toNat < data.length := by
    subst hnnv; have : (W64 0).toNat = 0 := rfl
    omega
  have hinv : (j = 0 ∧ nnv.toNat = 0 ∧ mj = m ∧ ys = xs) ∨
      (mj = pwPost m o.toNat data.length j ∧ os.PwOut m o.toNat data j xs ys) :=
    .inl ⟨hj0.symm, by subst hnnv; rfl, hmj, hy⟩
  have hcj : PwCut o.toNat data.length j := by unfold PwCut; exact ⟨.inl hj0.symm, .inl hj0.symm⟩
  have hcn : nnv.toNat = 0 ∨ (o.toNat + nnv.toNat) % osPageSize = 0 := by
    left; subst hnnv; rfl
  clear hmj hy hj0 hnnv
  wp_for_bind
  iloeb as IH generalizing %j %nnv %mj %ys %hnn %hnl %hj %hinv %hcj %hcn Hm Hbs Hc Hosfd Hsl Hfd Ho HΦ
  wp_for_step
  -- one attempt, from `nn`
  have hnnz : sint.Z nnv = nnv.toNat := by
    simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have hnnn : sint.nat nnv = nnv.toNat := by simp [sint.nat, hnnz]
  try wp_auto
  have hmx : ¬ (sint.Z (W64 1073741824) < sint.Z (sl.len - nnv)) := by
    have hsub : sint.Z (sl.len - nnv) = sint.Z sl.len - sint.Z nnv := by
      have : sint.Z nnv ≤ sint.Z sl.len := by rw [hnnz, hslz]; omega
      have : 0 ≤ sint.Z nnv := by rw [hnnz]; omega
      word
    rw [hsub, hslz, hnnz, show sint.Z (W64 1073741824) = 1073741824 from rfl]; omega
  rw [decide_eq_false hmx]
  try wp_auto
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z sl.len ∧ sint.Z sl.len ≤ sint.Z sl.cap := by
    rw [hnnz, hslz]; omega
  rw [if_pos hsb]
  ihave ⟨Hsl1, Hsl2⟩ := (ownSlice_split_all nnv sl dqs data ⟨by omega, by omega⟩).1 $$ Hsl
  rw [hnnn]
  wp_apply wp_bytes_to_string _ (data.drop nnv.toNat) dqs $$ Hsl2 as Hsl2
  ihave Hsl := (ownSlice_split_all nnv sl dqs data ⟨by omega, by omega⟩).2 $$ [Hsl1 Hsl2]
  · rw [hnnn]; iframe
  -- the bytes and cells this attempt takes
  have hmsz : mj.size = pwSize m.size o.toNat j := by
    rcases hinv with ⟨rfl, -, rfl, -⟩ | ⟨rfl, -⟩
    · simp [pwSize]
    · rfl
  have hmaps : mj.maps = m.maps := by
    rcases hinv with ⟨-, -, rfl, -⟩ | ⟨rfl, -⟩ <;> simp [pwPost]
  have hyl : ys.length = min (o.toNat + data.length) (pwSize m.size o.toNat j) - o.toNat := by
    rcases hinv with ⟨rfl, -, -, rfl⟩ | ⟨-, h⟩
    · simp [pwSize, hxl]
    · exact h.1
  have hS := pwSize_off m.size o.toNat j nnv.toNat hgap hnn
  have hnny : nnv.toNat ≤ ys.length := by rw [hyl]; omega
  ihave ⟨Hbs1, Hbs2⟩ := (show osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) ys ⊢
      osBytes d.ino o.toNat (DFrac.own 1) (ys.take nnv.toNat) ∗
      osBytes d.ino (o.toNat + nnv.toNat) (DFrac.own 1) (ys.drop nnv.toNat) by
    conv => lhs; rw [← List.take_append_drop nnv.toNat ys]
    unfold osBytes
    refine (bytesG_append _ _ _ _ _ _).1.trans ?_
    rw [List.length_take, Nat.min_eq_left hnny]) $$ Hbs
  ihave ⟨Hc1, Hc2⟩ := mcellsAny_split m.maps o.toNat (o.toNat + nnv.toNat)
    (o.toNat + data.length) (by omega) (by omega) $$ Hc
  have hoffv : (o + nnv).toNat = o.toNat + nnv.toNat := by
    rw [BitVec.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hoffv' : 0 ≤ (o + nnv).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hoffv]; omega)]; omega
  have hdl : (data.drop nnv.toNat).length = data.length - nnv.toNat := List.length_drop
  have hdne : data.drop nnv.toNat ≠ [] := by
    intro h; have := congrArg List.length h; rw [hdl] at this; simp at this; omega
  have hend : o.toNat + nnv.toNat + (data.length - nnv.toNat) = o.toNat + data.length := by
    omega
  try wp_auto
  wp_stub os.fsPWrite.impl
  wp_apply wp_osPWriteStart fd (o + nnv) (data.drop nnv.toNat) dq d mj (ys.drop nnv.toNat)
    CoPset.subseteq_top hwr hoffv' (by rw [hoffv, hmsz]; exact hS) hdne
    (by rw [hoffv, hdl, List.length_drop, hyl, hmsz, hend]; omega)
    $$ Hinv Hosfd Hm [Hbs2] [Hc2] as %t %nst %- Hosfd Ht
  · rw [hoffv]; iexact Hbs2
  · rw [hoffv, hdl, hend, hmaps]; iexact Hc2
  wp_apply wp_osPWriteFinishW t d.ino (o + nnv).toNat (data.drop nnv.toNat) mj
    (ys.drop nnv.toNat) nst CoPset.subseteq_top $$ Hinv Ht as %k %e %zs %hke %hpc Hm Hbs2 Hc2 %-
  obtain ⟨hk, hke, -, -⟩ := hke
  rw [hdl] at hk
  have hpc' : PwCut (o.toNat + nnv.toNat) (data.length - nnv.toNat) k := by
    rw [hoffv, hdl] at hpc; exact hpc
  have hcj' : PwCut o.toNat data.length (max j (nnv.toNat + k)) :=
    pwCut_step _ _ _ _ _ hcj hnn hcn hk hnl hpc'
  -- the file as a write of the first `max j (nn + k)` bytes left it
  have hmeta : pwPost mj (o + nnv).toNat (data.drop nnv.toNat).length k =
      pwPost m o.toNat data.length (max j (nnv.toNat + k)) := by
    rw [hoffv, hdl]
    rcases hinv with ⟨rfl, h0, rfl, -⟩ | ⟨rfl, -⟩
    · rw [h0]; simp
    · exact pwPost_step m o.toNat data.length nnv.toNat j k hgap hnn hj hnl hk
  ihave Hm := (show osMeta (GF := GF) d.ino (DFrac.own 1)
      (pwPost mj (o + nnv).toNat (data.drop nnv.toNat).length k) ⊢
    osMeta d.ino (DFrac.own 1) (pwPost m o.toNat data.length (max j (nnv.toNat + k)))
      by rw [hmeta]) $$ Hm
  ihave Hbs := (show osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) (ys.take nnv.toNat) ∗
      osBytes d.ino (o + nnv).toNat (DFrac.own 1)
        (pwBytes mj.size (o + nnv).toNat (data.drop nnv.toNat) k nst (ys.drop nnv.toNat) zs) ⊢
      osBytes d.ino o.toNat (DFrac.own 1)
        (ys.take nnv.toNat ++ pwBytes (pwSize m.size o.toNat j) (o.toNat + nnv.toNat)
          (data.drop nnv.toNat) k nst (ys.drop nnv.toNat) zs) by
    rw [hoffv, hmsz]
    unfold osBytes
    refine BIBase.Entails.trans ?_ (bytesG_append _ _ _ _ _ _).2
    rw [List.length_take, Nat.min_eq_left hnny]) $$ [Hbs1 Hbs2]
  · iframe
  ihave Hc2 := mcells_any _ _ _ _ $$ Hc2
  ihave Hc := mcellsAny_merge m.maps o.toNat (o.toNat + nnv.toNat) (o.toNat + data.length)
    (by omega) (by omega) $$ [Hc1 Hc2]
  · rw [hoffv, hdl, hend, hmaps]; iframe
  have hys' := pwOut_step m o.toNat nnv.toNat data j k nst xs ys zs hgap hnn hj hk hxl
    (by rcases hinv with ⟨h1, h2, -, h3⟩ | ⟨-, h⟩
        · exact .inl ⟨h1, h2, h3⟩
        · exact .inr h)
  have hj' : max j (nnv.toNat + k) ≤ data.length := by omega
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ %(max j (nnv.toNat + k)) %nnv %_ %_ %(by omega) %hnl %hj' %(.inr ⟨rfl, hys'⟩)
      %hcj' %hcn Hm Hbs Hc Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  by_cases he0 : e = W64 0
  rotate_left
  · -- the attempt failed: `nn` written before it, the offset past them
    simp only [decide_eq_false he0, Bool.not_false]
    try wp_auto
    wp_apply os.wp_wrapErrno_ok _ inner name e he0 $$ Hn Hsys as %pe #Hok
    try wp_auto
    wp_for_post
    iapply HΦ
    isplitl [Hfd]
    · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    iframe Hsl Hosfd
    isplitl [Hm Hbs Hc]
    · iexists (max j (nnv.toNat + k)), _
      iframe
      ipureintro
      exact ⟨hj', hys', .inr ⟨(by intro h; cases h), by omega, hnl⟩⟩
    iright
    isplitr
    · ipureintro; intro h; cases h
    iexists inner; iframe; iassumption
  subst he0
  rw [show decide ((W64 0) = W64 0) = true from decide_eq_true rfl]
  simp only [Bool.not_true]
  try wp_auto
  have hWk : (W64 k).toNat = k := by
    simp only [W64]; rw [BitVec.toNat_ofInt]; omega
  have hnk : (nnv + W64 k).toNat = nnv.toNat + k := by
    rw [BitVec.toNat_add, hWk]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hfull : nnv + W64 k = sl.len
  · rw [decide_eq_true hfull]
    try wp_auto
    have hfk : nnv.toNat + k = data.length := by
      have := congrArg BitVec.toNat hfull; rw [hnk, hsl] at this
      simp only [W64] at this; rw [BitVec.toNat_ofInt] at this; omega
    wp_for_post
    iapply HΦ
    isplitl [Hfd]
    · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    iframe Hsl Hosfd
    isplitl [Hm Hbs Hc]
    · iexists (max j (nnv.toNat + k)), _
      iframe
      ipureintro
      exact ⟨hj', hys', .inl ⟨by omega, hsl, rfl⟩⟩
    ileft
    isplitr
    · ipureintro; rfl
    iexists inner; rw [← hsl]; iframe; iassumption
  · rw [decide_eq_false hfull]
    try wp_auto
    -- a short write: the next attempt from `nn + k`
    have hk0 : 0 < k := by
      rcases hke with ⟨hkk | hkk, -⟩ | hne
      · have : nnv.toNat + k ≠ data.length := by
          intro hc; apply hfull; apply BitVec.eq_of_toNat_eq
          rw [hnk, hsl]; simp only [W64]; rw [BitVec.toNat_ofInt]; omega
        omega
      · exact hkk
      · exact absurd rfl hne
    have hnl' : (nnv + W64 k).toNat < data.length := by
      rw [hnk]
      have : nnv.toNat + k ≠ data.length := by
        intro hc; apply hfull; apply BitVec.eq_of_toNat_eq
        rw [hnk, hsl]; simp only [W64]; rw [BitVec.toNat_ofInt]; omega
      omega
    have hcn' : (nnv + W64 k).toNat = 0 ∨ (o.toNat + (nnv + W64 k).toNat) % osPageSize = 0 := by
      rw [hnk]
      exact pwCut_short _ _ _ _ hk0 (by rw [hnk] at hnl'; omega) hpc' hk
    wp_for_post
    inext
    iapply IH $$ %(max j (nnv.toNat + k)) %(nnv + W64 k) %_ %_ %(by rw [hnk]; omega) %hnl'
      %hj' %(.inr ⟨rfl, hys'⟩) %hcj' %hcn' [Hm] [Hbs] [Hc] Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$] [$] [$]
    · iexact Hm
    · iexact Hbs
    · iexact Hc

/-- `f.Read(b)` on an open fd at the offset `o` of a non-empty `b` of at most `maxRW` bytes inside the file
(`o + len(b) ≤ size`, `< 2^62`), the bytes held at any fractions: a non-empty prefix of `b` (one
`read(2)`, which may be short) filled with the first of them and the offset moved past it; or an
error, the offset unchanged. -/
theorem os.File.Read.wp_spec (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (vs : List w8) (o : w64) (dq dqm dqb : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hrd : d.readable = true) (h0 : 0 ≤ o.toInt) (hn : 0 < vs.length) (hn2 : vs.length ≤ 0x40000000)
    (hin : o.toNat + vs.length ≤ m.size) (hxl : xs.length = vs.length)
    (hmax : o.toInt + vs.length < 2 ^ 62) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦* vs ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino dqm m ∗
        osBytes (GF := GF) d.ino o.toNat dqb xs }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Read")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ osFd fd dq d ∗ osMeta d.ino dqm m ∗
        osBytes d.ino o.toNat dqb xs ∗ ∃ vs' : List w8, sl ↦* vs' ∗ ⌜vs'.length = vs.length⌝ ∗
        ((∃ k : Nat, ⌜0 < k ∧ k ≤ vs.length ∧ n = W64 k ∧ err = interface.nil ∧
              vs' = (xs.map Prod.fst).take k ++ vs.drop k⌝ ∗ os.ownOff f (o + W64 k)) ∨
         (⌜n = W64 0 ∧ err ≠ interface.nil⌝ ∗ os.ownOff f o)) }} := by
  unfold os.ownFile os.ownOff
  wp_start as ⟨#Hinv, ⟨%inner, #Hf, Hfd, #Hn, #Hnb, #Hap, #Hsys⟩, ⟨%inner', #Hf', Ho⟩, Hsl, Hosfd, Hm, Hbs⟩
  try simp only [os.modelOffMax, os.modelSeekMax, os.modelMaxRW]
  icombine Hf Hf' gives %hin'
  cases hin'
  ihave #Hf2 := Hf
  iStructNamed Hf2
  icases ownSlice_len sl _ vs $$ Hsl with %Hlen
  icases ownSlice_wf sl _ vs $$ Hsl with %Hwf
  have hsl : sl.len = W64 vs.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2; word
  have hslz : sint.Z sl.len = vs.length := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z fd < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd)]
  try wp_auto
  have hl0 : ¬ sl.len = W64 0 := by
    intro h; rw [h, show sint.Z (W64 0) = 0 from rfl] at hslz; omega
  rw [decide_eq_false hl0]
  try wp_auto
  rw [decide_eq_false (show ¬ sint.Z o < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; simp only [sint.Z]; omega)]
  try wp_auto
  try wp_auto
  have hsum : sint.Z (o + sl.len) = o.toInt + vs.length := by
    rw [hsl]; simp only [sint.Z]; word
  rw [decide_eq_false (show ¬ sint.Z (W64 0x4000000000000000) ≤ sint.Z (o + sl.len) by
    rw [hsum, show sint.Z (W64 0x4000000000000000) = 2 ^ 62 from rfl]; omega)]
  try wp_auto
  wp_for_bind
  iloeb as IH generalizing Hosfd Hm Hbs Hsl Ho Hfd HΦ
  wp_for_step
  have hmx : ¬ (sint.Z (W64 1073741824) < sint.Z sl.len) := by
    rw [hslz, show sint.Z (W64 1073741824) = 1073741824 from rfl]; omega
  rw [decide_eq_false hmx]
  try wp_auto
  try wp_auto
  wp_stub os.fsPRead.impl
  wp_apply wp_osPRead fd o sl.len dq dqm dqb d m xs CoPset.subseteq_top hrd h0
    (by rw [hxl]; simp only [sint.Z] at hslz; have := BitVec.toInt_eq_toNat_cond sl.len; split at this <;> omega)
    $$ Hinv Hosfd Hm Hbs as %r %e %hre Hosfd Hm Hbs
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ Hosfd Hm Hbs Hsl Ho Hfd HΦ [$] [$] [$] [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  obtain ⟨k, hkl, rfl, hke0⟩ := hre
  by_cases he0 : e = W64 0
  rotate_left
  · simp only [decide_eq_false he0, Bool.not_false]
    try wp_auto
    wp_apply os.wp_wrapErrno _ inner name e $$ Hn as %pe
    wp_for_post
    iapply HΦ
    iframe Hosfd Hm Hbs
    isplitl [Hfd]
    · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    iexists vs
    iframe Hsl
    isplitr
    · ipureintro; rfl
    iright
    isplitr
    · ipureintro; exact ⟨rfl, by intro h; cases h⟩
    iexists inner; iframe; iassumption
  subst he0
  have hk0 : 0 < k := by
    rcases hke0 rfl with h | h
    · exact h
    · rw [h] at hxl; simp at hxl; omega
  rw [show decide ((W64 0) = W64 0) = true from decide_eq_true rfl]
  simp only [Bool.not_true]
  try wp_auto
  wp_apply wp_string_to_bytes ((xs.map Prod.fst).take k) as %tmp ⟨Htmp, -⟩
  wp_apply wp_slice_copy sl vs tmp ((xs.map Prod.fst).take k) (DFrac.own 1) $$ [Hsl Htmp]
    as %mm ⟨%hmm, Hsl, -⟩
  · iframe
  have hrl : ((xs.map Prod.fst).take k).length = k := by simp; omega
  have hmmv : sint.nat mm = k := by rw [hmm, hrl]; omega
  have hmmeq : mm = W64 k := by
    apply BitVec.eq_of_toInt_eq
    simp only [sint.nat, sint.Z] at hmmv hslz
    rw [show (W64 (k : Int)).toInt = k by
      rw [BitVec.toInt_eq_toNat_cond]; simp only [BitVec.toNat_ofInt]; split <;> omega]
    omega
  subst hmmeq
  have hk0' : ¬ (W64 (k : Int)) = W64 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at this; omega
  rw [decide_eq_false hk0']
  try wp_auto
  wp_for_post
  iapply HΦ
  iframe Hosfd Hm Hbs
  isplitl [Hfd]
  · iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  iexists _
  iframe Hsl
  isplitr
  · ipureintro; simp; omega
  ileft
  iexists k
  isplitr
  · ipureintro
    refine ⟨hk0, by omega, rfl, rfl, ?_⟩
    rw [hrl, List.take_of_length_le (by rw [hrl]; omega)]
  iexists inner; iframe; iassumption

end proof

end EtcdGrove
end Perennial
