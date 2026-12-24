/-
`(*os.File).Write` of any length (`Off.lean`'s `os.File.Write.wp_proofSpec` takes 1 byte to 1 GiB): the
model's own `pwrite` loop, proved as `WriteAt`'s of any length (`os.File.WriteAt.wp_proof_long`,
`WriteLong.lean`, its pure steps `WriteLongStep.lean`), and of an empty slice
(`os.File.Write.wp_empty`: the model's empty-`Write` branch, no extension step, the offset unchanged,
nil or an error). On an error the model returns the bytes the attempts before the failing one wrote,
`n`, and moves the offset past them (`o + n`; until 2026-12-04 any count and the offset lost, `-1`);
the file is as the failing attempt left it, which may have landed more (`n ≤ j`).
WAL W6 (2026-11-13, `wal-bridge`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.errors.OsErr
public import Perennial.Proof.internal.gomodel.Link
public import Proof.os.Off
public import Spec.os.WriteLong
public import Proof.os.WriteLongStep
public import Perennial.Golang.Theory.IfJoin
public import Proof.os.ErrorOk
public import Proof.errors.ErrKnown
public import Proof.github_com.mit_pdos.etcd_grove.OmegaOnly
public import GooseLang.Ext.Fs.WriteEmpty

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- `PwOutA` with everything announced is `PwOut`. -/
theorem os.PwOutA.pwOut {m : OsMeta} {off : Nat} {data : List w8} {j : Nat} {xs ys : List ByteG}
    (h : os.PwOutA m off data data.length j xs ys) : os.PwOut m off data j xs ys := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨h1, c0, extra, h2, h3, h4, h5⟩ := h.2 i hi
  have : i < data.length := by have := h.1; omega
  exact ⟨h1, c0, extra, h2, h3 this, h4, h5⟩

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]

/-- `f.Write(b)` of an empty `b` on an open fd: `(0, nil)` or `(0, err)`, the offset unchanged,
nothing else touched (the model's empty-`Write` branch: the extension's `WriteEmpty`, a zero-byte
`write(2)`); its error is `nil` or a `*PathError` of a nonzero errno (`osErrKnown`, #88 W3e: what
`errStrOk_of_osErrKnown` takes), and `nil` when `NE` holds (`NE` the caller's: the extension's step
from the fd `fd` has errno 0 under it, `wp_emptyNE`). `wp_empty`: with `NE` false and without
`osErrKnown`. -/
theorem os.File.Write.wp_proofEmptyG (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (dqs : DFrac) (o : w64) (hfd : 0 ≤ fd.toInt) (P : IProp GF) (NE : Prop)
    (hP : ∀ Φ : val → IProp GF, ⊢ osInv (GF := GF) -∗ P -∗ (∀ e : w64, ⌜NE → e = 0⌝ -∗ P -∗ Φ (#e)) -∗
      WP (ExternalOp Fs.fsExt.name "WriteEmpty" (Val (#fd))) {{ Φ }}) :
    {{ osInv (GF := GF) ∗ P ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 0 ∧ (NE → err = interface.nil)⌝ ∗ P ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗
        sl ↦*{dqs} ([] : List w8) ∗ fmtErrorOkOrNil err ∗ osErrKnown err }} := by
  unfold os.ownOff
  wp_start as ⟨#Hinv, HP, Hf, ⟨%inner, #Hfi, Ho⟩, Hsl⟩
  ihave #Hf2 := Hfi
  iStructNamed Hf2
  icases ownSlice_len sl _ ([] : List w8) $$ Hsl with %Hlen
  iunfold os.ownFile at Hf
  icases Hf with ⟨%inner0, #Hf0, Hfd0, #Hn0, #Hn0b, #Hap0, #Hsys0⟩
  icombine Hfi Hf0 gives %hin0
  cases hin0
  try wp_auto
  have hsl : sl.len = W64 0 := by
    have h1 := Hlen.1; have h2 := Hlen.2; simp only [sint.nat, sint.Z, List.length_nil] at h1 h2; word
  rw [decide_eq_false (show ¬ sint.Z fd < sint.Z (W64 0) by
    rw [show sint.Z (W64 0) = 0 from rfl]; exact Int.not_lt.2 hfd)]
  try wp_auto
  rw [hsl, decide_eq_true (rfl : W64 0 = W64 0)]
  try wp_auto
  wp_stub os.fsWriteEmpty.impl
  wp_apply hP $$ Hinv HP as %e %hne HP
  ihave Hf : os.ownFile f fd name dqf $$ [Hfd0]
  · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
  by_cases he : e = W64 0
  · subst he
    rw [decide_eq_true (rfl : W64 0 = W64 0)]
    try wp_auto
    iapply HΦ
    iframe HP Hf Hsl
    isplitr
    · ipureintro; exact ⟨rfl, fun _ => rfl⟩
    isplitl
    · iexists inner; iframe; iassumption
    isplitr
    · iapply fmtErrorOkOrNil_nil
    iapply osErrKnown_nil
  · rw [decide_eq_false he]
    try wp_auto
    wp_apply os.modelWrapErrno.wp_proofErrno _ inner name e $$ Hn0 as %pe #Hpe
    iapply HΦ
    iframe HP Hf Hsl
    isplitr
    · ipureintro; exact ⟨rfl, fun h => absurd (hne h) he⟩
    isplitl
    · iexists inner; iframe; iassumption
    isplitr
    · iapply os.errnoPathErr_fmtErrorOkOrNil _ e he $$ Hsys0 Hpe
    unfold osErrKnown
    iright
    iexists e
    isplitr
    · ipureintro; exact he
    iright
    iexact Hpe

/-- `f.Write(b)` of an empty `b` on an open fd: `(0, nil)` or `(0, err)`, the offset unchanged,
nothing else touched; its error is `nil` or a `*PathError` of a nonzero errno (`osErrKnown`). -/
theorem os.File.Write.wp_emptyK (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (dqs : DFrac) (o : w64) (hfd : 0 ≤ fd.toInt) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 0⌝ ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗ sl ↦*{dqs} ([] : List w8) ∗
        fmtErrorOkOrNil err ∗ osErrKnown err }} := by
  iintro %Φ ⟨#Hinv, Hf, Ho, Hsl⟩ HΦ
  iapply os.File.Write.wp_proofEmptyG f fd name dqf sl dqs o hfd emp False
    (fun Φ' => by
      iintro #Hinv' - HΦ'
      iapply wp_osWriteEmpty fd CoPset.subseteq_top _ $$ Hinv'
      iintro %e
      iapply HΦ' $$ %e [] []
      · ipureintro; exact False.elim
      · iempintro) $$ [Hf Ho Hsl]
  · isplitr
    · iexact Hinv
    isplitr
    · iempintro
    iframe
  inext
  iintro %n %err ⟨%hn, -, Hf, Ho, Hsl, #Hek, #Hk⟩
  iapply HΦ
  iframe Hf Ho Hsl Hek Hk
  ipureintro; exact hn.1

/-- `wp_empty` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem os.File.Write.wp_emptyErr (E : GoInterface → IProp GF) [OsErr E] (f : Loc) (fd : w64) (name : GoString)
    (dqf : DFrac) (sl : GoSlice) (dqs : DFrac) (o : w64) (hfd : 0 ≤ fd.toInt) :
    {{ syscall.errnoOk (GF := GF) ∗ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 0⌝ ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗ sl ↦*{dqs} ([] : List w8) ∗
        errOrNil E err }} := by
  iintro %Φ ⟨#Hsys, Hpre⟩ HΦ
  iapply os.File.Write.wp_emptyK f fd name dqf sl dqs o hfd $$ Hpre
  inext
  iintro %n %err ⟨%hn, Hf, Ho, Hsl, -, #Hek⟩
  iapply HΦ
  iframe Hf Ho Hsl
  isplitr
  · ipureintro; exact hn
  iapply (osErrKnown_osErrOrNil E err) $$ Hsys Hek

/-- `f.Write(b)` of an empty `b` on an open fd (`wp_emptyK` without its `osErrKnown`). -/
theorem os.File.Write.wp_empty (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (dqs : DFrac) (o : w64) (hfd : 0 ≤ fd.toInt) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} ([] : List w8) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 0⌝ ∗ os.ownFile f fd name dqf ∗ os.ownOff f o ∗ sl ↦*{dqs} ([] : List w8) ∗
        fmtErrorOkOrNil err }} := by
  iintro %Φ Hpre HΦ
  iapply os.File.Write.wp_emptyK f fd name dqf sl dqs o hfd $$ Hpre
  inext
  iintro %n %err ⟨%hn, Hf, Ho, Hsl, #Hek, -⟩
  iapply HΦ
  iframe Hf Ho Hsl Hek
  ipureintro; exact hn

/-- **`f.Write(b)` of an empty `b` on a writable fd of a file** (`osFd`, any fraction): `wp_emptyK`,
and no error when the file system does not fail on any file (`FsNoErrIno`: `NoIoErr`'s `WriteEmpty`
clause; 2026-12-11, etcd-grove#92: what `fileutil.IsDirWriteable`'s `WriteFile`, and so `wal.Create`,
need to be error-free). -/
theorem os.File.Write.wp_emptyNE (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice)
    (dqs : DFrac) (o : w64) (dq : DFrac) (d : OsFd) (hfd : 0 ≤ fd.toInt) (hw : d.writable = true) :
    {{ osInv (GF := GF) ∗ osFd (GF := GF) fd dq d ∗ os.ownFile (GF := GF) f fd name dqf ∗
        os.ownOff (GF := GF) f o ∗ sl ↦*{dqs} ([] : List w8) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ⌜n = W64 0 ∧ (FsNoErrIno → err = interface.nil)⌝ ∗ osFd fd dq d ∗ os.ownFile f fd name dqf ∗
        os.ownOff f o ∗ sl ↦*{dqs} ([] : List w8) ∗ fmtErrorOkOrNil err ∗ osErrKnown err }} :=
  os.File.Write.wp_proofEmptyG f fd name dqf sl dqs o hfd (osFd (GF := GF) fd dq d) FsNoErrIno
    (fun Φ => wp_osWriteEmptyW fd dq d hw CoPset.subseteq_top Φ)

set_option maxHeartbeats 2000000 in
/-- `f.Write(b)` of a non-empty `b` of any length on an open fd at the offset `o` (`0 ≤ o ≤ size`,
`o + len(b) < 2^62`): the model's own `pwrite` loop at `o + nn` (`nn` the bytes the earlier attempts
wrote, in chunks of at most `maxRW`, `EINTR` retried), proved as `WriteAt`'s of any length
(`os.File.WriteAt.wp_proof_long`, `WriteLong.lean`). On success `len(b)`, the offset past `b`, the
file as a write of all of `b` left it (`PwOut`, `pwPost`); on an error the file as a write that
announced its first `A` bytes and landed its first `j` left it (`PwOutA`, `pwPostE`, as `specLong`'s
failure), the count `n` the bytes the attempts before the failing one wrote (`n ≤ j`, `n < len(b)`:
the failing attempt may have landed more, which Go does not count), and the offset `o + n`. The
error is `nil` or a `*PathError` of a nonzero errno (`osErrKnown`, #88 W3e). `wp_long`: without it. -/
theorem os.File.Write.wp_proofLongK
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (o : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (h0 : 0 ≤ o.toInt) (hle : o.toNat ≤ m.size)
    (hlo : m.lo ≤ m.size) (hn : 0 < data.length)
    (hxs : xs.length = min (o.toNat + data.length) m.size - o.toNat)
    (hmax : o.toInt + data.length < 2 ^ 62) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
        osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) xs ∗
        mcellsAny (GF := GF) m.maps o.toNat (o.toNat + data.length) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
        mcellsAny m.maps o.toNat (o.toNat + data.length) ∗
        ((∃ ys : List ByteG, ⌜err = interface.nil ∧ n = W64 data.length ∧
              os.PwOut m o.toNat data data.length xs ys⌝ ∗
            osMeta d.ino (DFrac.own 1) (pwPost m o.toNat data.length data.length) ∗
            osBytes d.ino o.toNat (DFrac.own 1) ys ∗ os.ownOff f (o + W64 data.length)) ∨
         (∃ (j A E : Nat) (ys : List ByteG), ⌜err ≠ interface.nil ∧ j ≤ A ∧ A ≤ data.length ∧
              n.toNat ≤ j ∧ n.toNat < data.length ∧
              os.PwOutA m o.toNat data A j xs ys ∧ os.PwCutE o.toNat data.length j E ∧
              (¬ FsNoErrIno ∨ maxBytes < o.toNat + data.length)⌝ ∗
            osMeta d.ino (DFrac.own 1) (os.pwPostE m o.toNat A j E) ∗
            osBytes d.ino o.toNat (DFrac.own 1) ys ∗ os.ownOff f (o + n))) ∗
        fmtErrorOkOrNil err ∗ osErrKnown err }} := by
  have hgap := hle
  have hxl := hxs
  unfold os.ownOff
  wp_start as ⟨#Hinv, Hf, ⟨%inner, #Hfi, Ho⟩, Hsl, Hosfd, Hm, Hbs, Hc⟩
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
  have hbig : o.toNat + data.length < 2 ^ 63 := by
    have := BitVec.toInt_eq_toNat_cond o; split at this <;> omega
  have hslz : sint.Z sl.len = data.length := by
    have h1 := Hlen.1; have h2 := Hlen.2
    simp only [sint.nat, sint.Z] at h1 h2 ⊢; omega
  try simp only [os.modelMaxRW]
  -- the invariant: the file as a write that announced its first `A` bytes and wrote its first
  -- `j` left it, `nn ≤ j` of them written, the last whole chunk ending at `E`
  obtain ⟨nnv, hnnv⟩ : ∃ nnv : w64, nnv = W64 0 := ⟨_, rfl⟩
  ihave Hnnp : (nn_ptr ↦ nnv : IProp GF) $$ [nn]
  · rw [hnnv]; iexact nn
  obtain ⟨mj, hmj⟩ : ∃ mj, mj = m := ⟨_, rfl⟩
  ihave Hm := (show osMeta (GF := GF) d.ino (DFrac.own 1) m ⊢ osMeta d.ino (DFrac.own 1) mj by
    rw [hmj]) $$ Hm
  obtain ⟨ys, hy⟩ : ∃ ys, ys = xs := ⟨_, rfl⟩
  ihave Hbs := (show osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) xs ⊢
    osBytes d.ino o.toNat (DFrac.own 1) ys by rw [hy]) $$ Hbs
  obtain ⟨j, hj0⟩ : ∃ j : Nat, j = 0 := ⟨_, rfl⟩
  obtain ⟨A, hA0⟩ : ∃ A : Nat, A = 0 := ⟨_, rfl⟩
  obtain ⟨E, hE0⟩ : ∃ E : Nat, E = 0 := ⟨_, rfl⟩
  have hnn0 : nnv.toNat = 0 := by subst hnnv; rfl
  have hnn : nnv.toNat ≤ j := by omega
  have hnl : nnv.toNat < data.length := by omega
  have hj : j ≤ A := by omega
  have hAl : A ≤ data.length := by omega
  have hAn : A ≤ nnv.toNat + 0x40000000 := by omega
  have hEj : E ≤ j := by omega
  have hjA : j = A → E = A := by omega
  have hinv : (A = 0 ∧ mj = m) ∨ (0 < A ∧ mj = os.pwPostE m o.toNat A j E) := .inl ⟨hA0, hmj⟩
  have hout : os.PwOutA m o.toNat data A j xs ys := by
    rw [hA0, hj0, hy]; exact pwOutA_zero m o.toNat data xs hxl
  have hcj : os.PwCutE o.toNat data.length j E := by
    left; unfold PwCut; exact ⟨.inl hj0, .inl hj0⟩
  clear hmj hy hj0 hA0 hE0 hnnv hnn0
  wp_for_bind
  iloeb as IH generalizing %j %A %E %nnv %mj %ys %hnn %hnl %hj %hAl %hAn %hEj %hjA %hinv %hout %hcj
    Hm Hbs Hc Hosfd Hsl Hfd Ho HΦ
  wp_for_step
  -- one attempt, from `nn`, of the chunk `[nn, nn + c)`
  have hnnz : sint.Z nnv = nnv.toNat := by
    simp only [sint.Z]; rw [BitVec.toInt_eq_toNat_of_lt (by omega)]
  have hnnn : sint.nat nnv = nnv.toNat := by simp [sint.nat, hnnz]
  try wp_auto
  have hsub : sint.Z (sl.len - nnv) = data.length - nnv.toNat := by
    have : sint.Z nnv ≤ sint.Z sl.len := by rw [hnnz, hslz]; omega
    have : 0 ≤ sint.Z nnv := by rw [hnnz]; omega
    have : sint.Z (sl.len - nnv) = sint.Z sl.len - sint.Z nnv := by word
    rw [this, hslz, hnnz]
  obtain ⟨A', hA'd⟩ : ∃ A' : Nat, A' = min data.length (nnv.toNat + 0x40000000) := ⟨_, rfl⟩
  have hAA' : A ≤ A' := by omega
  have hnA' : nnv.toNat < A' := by omega
  have hA'l : A' ≤ data.length := by omega
  have h2p30 : sint.Z (W64 1073741824) = 1073741824 := rfl
  wp_if_join (fun v => iprop(⌜v = executeVal⌝ ∗ (∃ mx : w64, max_ptr ↦ mx ∗ ⌜sint.Z mx = A'⌝) ∗
      (nn_ptr ↦ nnv : IProp GF))) with [max Hnnp]
  · try wp_auto
    isplitr
    · ipureintro; first | rfl | trivial
    isplitr [Hnnp]
    · iexists (nnv + W64 1073741824)
      iframe
      ipureintro
      rw [hsub, h2p30] at Hif
      rw [wl_add30 nnv (by rw [hnnz]; omega) (by rw [hnnz]; omega), hnnz]; omega
    · iframe
  · try wp_auto
    isplitr
    · ipureintro; first | rfl | trivial
    isplitr [Hnnp]
    · iexists sl.len
      iframe
      ipureintro
      rw [hsub, h2p30] at Hif
      rw [hslz]; omega
    · iframe
  iintro %v ⟨%hv, ⟨%mx, Hmax, %hmxz⟩, Hnnp⟩
  subst hv
  try wp_auto
  have hmxt := wl_toNat_of_sintZ mx A' hmxz
  have hmxn : sint.nat mx = A' := by simp [sint.nat, hmxz]
  have hsb : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z mx ∧ sint.Z mx ≤ sint.Z sl.cap := by
    rw [hnnz, hmxz]; omega
  rw [if_pos hsb]
  have hsb2 : 0 ≤ sint.Z nnv ∧ sint.Z nnv ≤ sint.Z mx ∧ sint.Z mx ≤ sint.Z sl.len := by
    rw [hnnz, hmxz, hslz]; omega
  ihave ⟨Hsl1, Hsl2, Hsl3⟩ := (ownSlice_slice nnv mx sl dqs data hsb2).1 $$ Hsl
  rw [hnnn, hmxn]
  wp_apply wp_bytes_to_string _ (subslice nnv.toNat A' data) dqs $$ Hsl2 as Hsl2
  ihave Hsl := (ownSlice_slice nnv mx sl dqs data hsb2).2 $$ [Hsl1 Hsl2 Hsl3]
  · rw [hnnn, hmxn]; iframe
  have hdc : subslice nnv.toNat A' data = (data.drop nnv.toNat).take (A' - nnv.toNat) := by
    simp only [subslice, List.drop_take]
  rw [hdc]
  -- the bytes and cells this attempt takes
  have hmsz : mj.size = pwSize m.size o.toNat j := by
    rcases hinv with ⟨hA0, rfl⟩ | ⟨-, rfl⟩
    · have : j = 0 := by omega
      subst this; simp [pwSize]
    · rfl
  have hmaps : mj.maps = m.maps := by
    rcases hinv with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · exact pwPostE_maps _ _ _ _ _
  have hyl : ys.length = min (o.toNat + data.length) (pwSize m.size o.toNat j) - o.toNat :=
    hout.1
  have hS := pwSize_off m.size o.toNat j nnv.toNat hgap hnn
  have hnny : nnv.toNat ≤ ys.length := by rw [hyl]; omega
  ihave ⟨Hbs1, Hbs2, Hbs3⟩ := wl_osBytes_split3 d.ino o.toNat nnv.toNat (A' - nnv.toNat) ys hnny
    $$ Hbs
  ihave ⟨Hc1, Hc2⟩ := mcellsAny_split m.maps o.toNat (o.toNat + nnv.toNat)
    (o.toNat + data.length) (by omega) (by omega) $$ Hc
  ihave ⟨Hc2, Hc3⟩ := mcellsAny_split m.maps (o.toNat + nnv.toNat) (o.toNat + A')
    (o.toNat + data.length) (by omega) (by omega) $$ Hc2
  have hoffv : (o + nnv).toNat = o.toNat + nnv.toNat := by
    rw [BitVec.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hoffv' : 0 ≤ (o + nnv).toInt := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hoffv]; omega)]; omega
  have hdl : ((data.drop nnv.toNat).take (A' - nnv.toNat)).length = A' - nnv.toNat := by
    simp only [List.length_take, List.length_drop]; omega
  have hdne : (data.drop nnv.toNat).take (A' - nnv.toNat) ≠ [] := by
    intro h; have := congrArg List.length h; rw [hdl] at this; simp at this; omega
  have hy2 : ((ys.drop nnv.toNat).take (A' - nnv.toNat)).length =
      min (A' - nnv.toNat) (ys.length - nnv.toNat) := by
    simp only [List.length_take, List.length_drop]
  have hend : o.toNat + nnv.toNat + (A' - nnv.toNat) = o.toNat + A' := by omega
  try wp_auto
  wp_stub os.fsPWrite.impl
  wp_apply wp_osPWriteStart fd (o + nnv) ((data.drop nnv.toNat).take (A' - nnv.toNat)) dq d mj
    ((ys.drop nnv.toNat).take (A' - nnv.toNat))
    CoPset.subseteq_top hwr hoffv' (by rw [hoffv, hmsz]; exact hS) hdne
    (by rw [hoffv, hdl, hy2, hyl, hmsz]; omega_only [hA'l])
    $$ Hinv Hosfd Hm [Hbs2] [Hc2] as %t %nst %- Hosfd Ht
  · rw [hoffv]; iexact Hbs2
  · rw [hoffv, hdl, hmaps, hend]
    iexact Hc2
  wp_apply wp_osPWriteFinishW t d.ino (o + nnv).toNat ((data.drop nnv.toNat).take (A' - nnv.toNat))
    mj ((ys.drop nnv.toNat).take (A' - nnv.toNat)) nst CoPset.subseteq_top $$ Hinv Ht
    as %k %e %zs %hke %hpc Hm Hbs2 Hc2 %hneW
  obtain ⟨hk, hke, -, -⟩ := hke
  rw [hdl] at hk
  have hpc' : PwCut (o.toNat + nnv.toNat) (A' - nnv.toNat) k := by
    rw [hoffv, hdl] at hpc; exact hpc
  have hcj' := pwCutE_step o.toNat data.length nnv.toNat j A A' E k hcj hnn hj hAA' hnA' hk hjA
    hpc'
  -- the file as a write that announced `A'` and wrote `max j (nn + k)` left it
  have hmeta : pwPost mj (o + nnv).toNat ((data.drop nnv.toNat).take (A' - nnv.toNat)).length k =
      os.pwPostE m o.toNat A' (max j (nnv.toNat + k)) (if k = A' - nnv.toNat then A' else E) := by
    rw [hoffv, hdl]
    rcases hinv with ⟨hA0, hm⟩ | ⟨hA0, hm⟩ <;> rw [hm]
    · have h1 : j = 0 := by omega
      have h2 : nnv.toNat = 0 := by omega
      have h3 : E = 0 := by omega
      rw [h1, h2, h3, Nat.add_zero, Nat.sub_zero, Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
      exact pwPostE_base m o.toNat A' k (by omega)
    · exact pwPostE_step m o.toNat A j E nnv.toNat A' k hgap hlo hnn hj hA0 hAA' hnA' hk hEj
  rw [hmeta]
  have hrest := pwBytes_rest mj.size o.toNat nnv.toNat (A' - nnv.toNat) k nst data.length
    ((data.drop nnv.toNat).take (A' - nnv.toNat)) ys zs (by rw [hyl, hmsz])
    (by rw [hmsz]; exact hS) (by omega) hdl
  rw [hoffv]
  ihave Hbs := wl_osBytes_merge3 d.ino o.toNat nnv.toNat (ys.take nnv.toNat)
    (pwBytes mj.size (o.toNat + nnv.toNat) ((data.drop nnv.toNat).take (A' - nnv.toNat)) k nst
      ((ys.drop nnv.toNat).take (A' - nnv.toNat)) zs)
    ((ys.drop nnv.toNat).drop (A' - nnv.toNat)) ((ys.drop nnv.toNat).take (A' - nnv.toNat))
    (by rw [List.length_take, Nat.min_eq_left hnny]) hrest $$ [Hbs1 Hbs2 Hbs3]
  · iframe
  rw [hmsz]
  ihave Hc2 := mcells_any _ _ _ _ $$ Hc2
  ihave Hc := mcellsAny_merge m.maps (o.toNat + nnv.toNat) (o.toNat + A')
    (o.toNat + data.length) (by omega) (by omega) $$ [Hc2 Hc3]
  · rw [hdl, hmaps, hend]
    iframe
  ihave Hc := mcellsAny_merge m.maps o.toNat (o.toNat + nnv.toNat) (o.toNat + data.length)
    (by omega) (by omega) $$ [Hc1 Hc]
  · iframe
  have hys' := pwOutA_step m o.toNat nnv.toNat data A j A' k nst xs ys zs hgap hnn hj hAA' hA'l
    hnA' hk hxl hout
  have hj' : max j (nnv.toNat + k) ≤ A' := by omega
  have hEj' : (if k = A' - nnv.toNat then A' else E) ≤ max j (nnv.toNat + k) := by
    split <;> omega
  have hjA' : max j (nnv.toNat + k) = A' → (if k = A' - nnv.toNat then A' else E) = A' := by
    split <;> omega
  have hinv' : (A' = 0 ∧ os.pwPostE m o.toNat A' (max j (nnv.toNat + k))
        (if k = A' - nnv.toNat then A' else E) = m) ∨
      (0 < A' ∧ os.pwPostE m o.toNat A' (max j (nnv.toNat + k))
          (if k = A' - nnv.toNat then A' else E) =
        os.pwPostE m o.toNat A' (max j (nnv.toNat + k)) (if k = A' - nnv.toNat then A' else E)) :=
    .inr ⟨by omega, rfl⟩
  have hnn1 : nnv.toNat ≤ max j (nnv.toNat + k) := by omega
  have hAn1 : A' ≤ nnv.toNat + 0x40000000 := by omega_only [hA'd]
  have hsln := wl_len_eq sl data.length hslz (by omega_only [h0, hmax])
  by_cases he4 : e = W64 4
  · rw [decide_eq_true he4]
    try wp_auto
    wp_for_post
    inext
    iapply IH $$ %(max j (nnv.toNat + k)) %A' %_ %nnv %_ %_ %hnn1 %hnl %hj' %hA'l %hAn1
      %hEj' %hjA' %hinv' %hys' %hcj' Hm Hbs Hc Hosfd Hsl Hfd Ho HΦ [$] [$] [$] [$] [$] [$] [$] [$]
  rw [decide_eq_false he4]
  try wp_auto
  by_cases he0 : e = W64 0
  rotate_left
  · -- the attempt failed: `nn` written before it, the offset past them
    simp only [decide_eq_false he0, Bool.not_false]
    try wp_auto
    wp_apply os.modelWrapErrno.wp_proofErrno _ inner name e $$ Hn as %pe #Hpe
    ihave #Hokn := os.errnoPathErr_fmtErrorOkOrNil _ e he0 $$ Hsys Hpe
    ihave #Hkn : osErrKnown (GF := GF) pe $$ []
    · unfold osErrKnown
      iright
      iexists e
      isplitr
      · ipureintro; exact he0
      iright
      iexact Hpe
    ihave %hpe0 := os.errnoPathErr_ne pe e $$ Hpe
    try wp_auto
    wp_for_post
    iapply HΦ
    iframe Hokn Hkn
    isplitl [Hfd]
    · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    iframe Hsl Hosfd Hc
    iright
    iexists (max j (nnv.toNat + k)), A', (if k = A' - nnv.toNat then A' else E), _
    iframe Hm Hbs
    isplitr
    · ipureintro
      exact ⟨hpe0, hj', hA'l, hnn1, hnl, hys', hcj',
        (hneW he0).imp_right (fun h => by rw [hoffv] at h; omega)⟩
    iexists inner; iframe; iassumption
  subst he0
  rw [show decide ((W64 0) = W64 0) = true from decide_eq_true rfl]
  simp only [Bool.not_true]
  try wp_auto
  have hWk : (W64 k).toNat = k := wl_W64_toNat k (by omega)
  have hnk : (nnv + W64 k).toNat = nnv.toNat + k := by
    rw [BitVec.toNat_add, hWk]; exact Nat.mod_eq_of_lt (by omega)
  have hlenN : (W64 data.length).toNat = data.length := wl_W64_toNat _ (by omega)
  by_cases hfull : nnv + W64 k = sl.len
  · rw [decide_eq_true hfull]
    try wp_auto
    have hfk : nnv.toNat + k = data.length := by
      have := congrArg BitVec.toNat hfull; rw [hnk, hsln, hlenN] at this; exact this
    have hA' : A' = data.length := by omega
    have hjn : max j (nnv.toNat + k) = data.length := by omega_only [hj', hfk, hA']
    have hkA : k = A' - nnv.toNat := by omega
    ihave #Hokn := (EtcdGrove.fmtErrorOkOrNil_nil (GF := GF))
    ihave #Hkn := (osErrKnown_nil (GF := GF))
    wp_for_post
    iapply HΦ
    iframe Hokn Hkn
    isplitl [Hfd]
    · unfold os.ownFile; iexists inner; iframe; (repeat' isplitl []) <;> iassumption
    iframe Hsl Hosfd Hc
    ileft
    iexists _
    rw [if_pos hkA, hjn, hA', pwPostE_self]
    iframe Hm
    rw [hjn, hA'] at hys'
    isplitr
    · ipureintro; exact ⟨rfl, hsln, os.PwOutA.pwOut hys'⟩
    isplitl [Hbs]
    · iexact Hbs
    iexists inner; rw [← hsln]; iframe; iassumption
  · rw [decide_eq_false hfull]
    try wp_auto
    -- a short write, or a whole chunk: the next attempt from `nn + k`
    have hnk' : nnv.toNat + k ≠ data.length := by
      intro hc; apply hfull; apply BitVec.eq_of_toNat_eq
      rw [hnk, hsln, hlenN]; exact hc
    have hnl' : (nnv + W64 k).toNat < data.length := by rw [hnk]; omega
    have hnn2 : (nnv + W64 k).toNat ≤ max j (nnv.toNat + k) := by rw [hnk]; omega_only []
    have hAn2 : A' ≤ (nnv + W64 k).toNat + 0x40000000 := by rw [hnk]; omega
    wp_for_post
    inext
    iapply IH $$ %(max j (nnv.toNat + k)) %A' %_ %(nnv + W64 k) %_ %_ %hnn2 %hnl'
      %hj' %hA'l %hAn2 %hEj' %hjA' %hinv' %hys' %hcj' [Hm] [Hbs] [Hc] Hosfd Hsl Hfd Ho HΦ
      [$] [$] [$] [$] [$] [$] [$] [$]
    · iexact Hm
    · iexact Hbs
    · iexact Hc


/-- `f.Write(b)` of a non-empty `b` (`wp_proofLongK` without its `osErrKnown`). -/
theorem os.File.Write.wp_long
    (f : Loc) (fd : w64) (name : GoString) (dqf : DFrac) (sl : GoSlice) (data : List w8)
    (dqs : DFrac) (o : w64) (dq : DFrac) (d : OsFd) (m : OsMeta) (xs : List ByteG)
    (hfd : 0 ≤ fd.toInt) (hwr : d.writable = true) (h0 : 0 ≤ o.toInt) (hle : o.toNat ≤ m.size)
    (hlo : m.lo ≤ m.size) (hn : 0 < data.length)
    (hxs : xs.length = min (o.toNat + data.length) m.size - o.toNat)
    (hmax : o.toInt + data.length < 2 ^ 62) :
    {{ osInv (GF := GF) ∗ os.ownFile (GF := GF) f fd name dqf ∗ os.ownOff (GF := GF) f o ∗
        sl ↦*{dqs} data ∗ osFd (GF := GF) fd dq d ∗ osMeta (GF := GF) d.ino (DFrac.own 1) m ∗
        osBytes (GF := GF) d.ino o.toNat (DFrac.own 1) xs ∗
        mcellsAny (GF := GF) m.maps o.toNat (o.toNat + data.length) }}
      (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"Write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        os.ownFile f fd name dqf ∗ sl ↦*{dqs} data ∗ osFd fd dq d ∗
        mcellsAny m.maps o.toNat (o.toNat + data.length) ∗
        ((∃ ys : List ByteG, ⌜err = interface.nil ∧ n = W64 data.length ∧
              os.PwOut m o.toNat data data.length xs ys⌝ ∗
            osMeta d.ino (DFrac.own 1) (pwPost m o.toNat data.length data.length) ∗
            osBytes d.ino o.toNat (DFrac.own 1) ys ∗ os.ownOff f (o + W64 data.length)) ∨
         (∃ (j A E : Nat) (ys : List ByteG), ⌜err ≠ interface.nil ∧ j ≤ A ∧ A ≤ data.length ∧
              n.toNat ≤ j ∧ n.toNat < data.length ∧
              os.PwOutA m o.toNat data A j xs ys ∧ os.PwCutE o.toNat data.length j E ∧
              (¬ FsNoErrIno ∨ maxBytes < o.toNat + data.length)⌝ ∗
            osMeta d.ino (DFrac.own 1) (os.pwPostE m o.toNat A j E) ∗
            osBytes d.ino o.toNat (DFrac.own 1) ys ∗ os.ownOff f (o + n))) ∗
        fmtErrorOkOrNil err }} := by
  iintro %Φ Hpre HΦ
  iapply os.File.Write.wp_proofLongK f fd name dqf sl data dqs o dq d m xs hfd hwr h0 hle hlo hn hxs hmax $$ Hpre
  inext
  iintro %n %err ⟨Hf, Hsl, Hfd, Hc, Hres, #Hek, -⟩
  iapply HΦ
  iframe Hf Hsl Hfd Hc Hres Hek

end proof

end EtcdGrove
end Perennial
