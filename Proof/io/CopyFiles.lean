/-
The WAL copies from a `*fileutil.LockedFile` (`io.CopyFiles.spec`) and etcdutl restores from
an ordinary `*os.File` (`wp_proofPlain`). Both call `(*os.File).WriteTo` to copy into a new or
truncated file. The shared proof uses Perennial's `io.Copy`/`copyBuffer` and this repository's `os`
(translated: `File.WriteTo`, `writeTo`, `genericWriteTo`, `File.ReadFrom`, ...; trusted: `readFrom`,
`copyFileRange`, `spliceToFile`, `model.copyFileRangeRound`, `TrustedCode/os.lean`) and the extension's
read and write: the source's promoted `WriteTo` finds no `sendfile` destination (`bf`'s `rawConn` has no
poll descriptor), `genericWriteTo` copies into `bf`'s `ReadFrom` (`os.File.ReadFrom.wp_proofCp`: `copy_file_range`
rounds, then `genericReadFrom`'s loop). Takes `File.WriteAt`'s spec of any length (the loop's `File.Write`).
Lean-first.
-/
module

public import Spec.io.CopyFiles
public import Proof.io.CopyFrom

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [os.Assumptions]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

omit [go.BasicIntoValInj] sem [os.Assumptions] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] in
/-- The new destination (`O_TRUNC`'s `trFile i True`) is the copy's at `0`. -/
theorem io.trFile_copyDst (i : Ino) :
    trFile (GF := GF) i True ⊢ io.copyDst i (· = []) := by
  unfold trFile
  iintro ⟨%m, %xs, Hm, Hb, -, %h⟩
  obtain ⟨hl, h0, hmaps, hcut, hlo, hz, -⟩ := h
  have hx : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hl, h0 trivial])
  iapply (io.copyDst_intro i _ m xs ⟨hmaps, hcut, hlo, hz⟩ hl (by rw [hx]; rfl)) $$ [Hm Hb]
  iframe

omit [go.BasicIntoValInj] [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] in
theorem os.File.WriteTo.wp_proofCp (wp_WriteAt : os.File.WriteAt.specLong (GF := GF) (hG := hG))
    (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd) (f : Loc) (fds : w64) (ns : GoString)
    (ds : OsFd) (o : w64) (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hwr : dd.writable = true) (hrd : ds.readable = true) (hfdd : 0 ≤ fdd.toInt) (hfds : 0 ≤ fds.toInt)
    (_ho0 : 0 ≤ o.toInt) (hob : o.toNat ≤ bs.length) (hbs : bs.length = m.size) (hm : m.size < 2 ^ 61) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗ os.ownOff bf (W64 0) ∗
      trFile dd.ino True ∗
      os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
      os.ownOff f o ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs }}
    (App (Val (f @!! go.GoType.PointerType os.File.ty @!! go!"WriteTo"))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #bf)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
      osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs ∗
      ⌜FsNoErrIno → o.toNat < bs.length → err = interface.nil⌝ ∗
      io.copyDst dd.ino (fun vs => err = interface.nil → vs = (bs.map (·.1)).drop o.toNat) ∗
      ∃ (od os' : w64), os.ownOff bf od ∗ os.ownOff f os' ∗
        ⌜err = interface.nil → os' = W64 bs.length ∧ od = W64 (bs.length - o.toNat)⌝ }} := by
  wp_start as ⟨#Hinv, #Hos, Hbf, Hfdd, Hbo, Htr, Hf, Hfds, Hfo, Hm, Hbs⟩
  iunfold os.ownFile at Hbf Hf
  icases Hbf with ⟨%ind, #Hbfp, Hdfd, #Hdn, #Hdsys⟩
  icases Hf with ⟨%ins, #Hfp, Hsfd, #Hsn, #Hssys⟩
  ihave %hbfn := typedPointsto_not_null bf _ _ $$ Hbfp
  ihave %hfn := typedPointsto_not_null f _ _ $$ Hfp
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  rw [decide_eq_false hfn]
  wp_auto
  wp_method_call
  wp_call
  try wp_auto
  -- `getPollFDAndNetwork(bf)`: `bf`'s `rawConn` has no poll descriptor
  wp_func_call
  wp_call
  try wp_auto
  have hsc : go.typeSetContains (go.GoType.PointerType os.File.ty) _root_.Perennial.syscall.Conn.ty = true := by
    go_type_set
  simp only [hsc, ↓reduceIte]
  wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_method_call
  wp_call
  try wp_auto
  rw [decide_eq_false hbfn]
  wp_auto
  wp_func_call
  wp_call
  try wp_auto
  have hpfd : go.typeSetContains (go.GoType.PointerType os.rawConn.ty)
      (go.GoType.InterfaceType [go.InterfaceElem.MethodElem go!"Network"
          (go.signature.Signature [] false [_root_.Perennial.internal.poll.String.ty]),
        go.InterfaceElem.MethodElem go!"PollFD"
          (go.signature.Signature [] false [go.GoType.PointerType _root_.Perennial.internal.poll.FD.ty])]) =
      false := by
    go_type_set
  simp only [hpfd]
  wp_auto
  rw [show (zero_val Bool) = false from rfl]
  wp_auto
  -- `genericWriteTo(f, bf)`: `io.Copy(bf, fileWithoutWriteTo{f})`, which calls `bf.ReadFrom`
  wp_func_call
  wp_call
  try wp_auto
  wp_func_call
  wp_call
  try wp_auto
  wp_func_call
  wp_call
  try wp_auto
  have hwt2 : go.typeSetContains os.fileWithoutWriteTo.ty _root_.Perennial.io.WriterTo.ty = false := by
    go_type_set
  have hrf : go.typeSetContains (go.GoType.PointerType os.File.ty) _root_.Perennial.io.ReaderFrom.ty = true := by
    go_type_set
  simp only [hwt2]
  wp_auto
  simp only [hrf, ↓reduceIte]
  wp_auto
  rw [show (zeroValDef : os.noWriteTo) = os.noWriteTo.mk from rfl]
  have hoN : W64 ((o.toNat : Int) + ((0 : Nat) : Int)) = o := by
    rw [show ((0 : Nat) : Int) = 0 from rfl, Int.add_zero]; word
  ihave HS : io.cpS bf f dd.ino o.toNat bs 0 $$ [Hbo Hfo Htr]
  · iunfold io.cpS
    rw [hoN]
    ihave Hd := io.trFile_copyDst dd.ino $$ Htr
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    iframe
    ipureintro; omega
  wp_apply (os.File.ReadFrom.wp_proofCp wp_WriteAt bf f fdd fds nd ns dd ds m qm qb bs o.toNat 0 hfdd hfds hwr hrd
    hbs hm) $$ [Hdfd Hsfd Hfdd Hfds Hm Hbs HS] as %n %err ⟨Hbf, Hfdd, Hf, Hfds, Hm, Hbs, Hne, HF⟩
  · iunfold os.ownFile
    iframe; iframe #
  iapply HΦ
  iunfold io.cpFin at HF
  iframe

theorem io.CopyFiles.wp_proof (wp_WriteAt : os.File.WriteAt.specLong (GF := GF) (hG := hG)) :
    io.CopyFiles.spec (GF := GF) (hG := hG) := by
  intro bf fdd nd dd lf f fds ns ds o qm qb m bs hwr hrd hfdd hfds ho0 hob hbs hm
  wp_start as ⟨#Hinv, #Hos, Hbf, Hfdd, Hbo, Htr, #Hlf, Hf, Hfds, Hfo, Hm, Hbs⟩
  iunfold fileutil.lockedFile at Hlf
  ihave #Hlf2 := Hlf
  iStructNamed Hlf2
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  have hwt : go.typeSetContains
      (go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty)
      _root_.Perennial.io.WriterTo.ty = true := by
    go_type_set
  simp only [hwt, ↓reduceIte]
  wp_auto
  wp_method_call
  wp_call
  try wp_auto
  wp_apply (os.File.WriteTo.wp_proofCp wp_WriteAt bf fdd nd dd f fds ns ds o qm qb m bs
    hwr hrd hfdd hfds ho0 hob hbs hm) $$ [Hbf Hfdd Hbo Htr Hf Hfds Hfo Hm Hbs] as %n %err ⟨Hbf, Hfdd, Hf, Hfds, Hm, Hbs, -, Hres⟩
  · iframe; iframe #
  iapply HΦ
  iframe

omit [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions] in
/-- Two ordinary files, as in etcdutl copyAndVerifyDB. -/
theorem io.CopyFiles.wp_proofPlain (wp_WriteAt : os.File.WriteAt.specLong (GF := GF) (hG := hG))
    (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd) (f : Loc) (fds : w64) (ns : GoString)
    (ds : OsFd) (o : w64) (qm qb : DFrac) (m : OsMeta) (bs : List ByteG)
    (hwr : dd.writable = true) (hrd : ds.readable = true) (hfdd : 0 ≤ fdd.toInt) (hfds : 0 ≤ fds.toInt)
    (ho0 : 0 ≤ o.toInt) (hob : o.toNat ≤ bs.length) (hbs : bs.length = m.size) (hm : m.size < 2 ^ 61) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗ os.ownOff bf (W64 0) ∗
      trFile dd.ino True ∗
      os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
      os.ownOff f o ∗ osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs }}
    (App (App (Val (@! _root_.Perennial.io.Copy))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #bf)))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #f)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownFile f fds ns (DFrac.own 1) ∗ osFd fds (DFrac.own 1) ds ∗
      osMeta ds.ino qm m ∗ osBytes ds.ino 0 qb bs ∗
      ⌜FsNoErrIno → o.toNat < bs.length → err = interface.nil⌝ ∗
      io.copyDst dd.ino (fun vs => err = interface.nil → vs = (bs.map (·.1)).drop o.toNat) ∗
      ∃ (od os' : w64), os.ownOff bf od ∗ os.ownOff f os' ∗
        ⌜err = interface.nil → os' = W64 bs.length ∧ od = W64 (bs.length - o.toNat)⌝ }} := by
  wp_start as ⟨#Hinv, #Hos, Hbf, Hfdd, Hbo, Htr, Hf, Hfds, Hfo, Hm, Hbs⟩
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  have hwt : go.typeSetContains
      (go.GoType.PointerType os.File.ty)
      _root_.Perennial.io.WriterTo.ty = true := by
    go_type_set
  simp only [hwt, ↓reduceIte]
  wp_auto
  wp_apply (os.File.WriteTo.wp_proofCp wp_WriteAt bf fdd nd dd f fds ns ds o qm qb m bs
    hwr hrd hfdd hfds ho0 hob hbs hm) $$ [Hbf Hfdd Hbo Htr Hf Hfds Hfo Hm Hbs] as %n %err Hres
  · iframe; iframe #
  iapply HΦ
  iexact Hres

end proof

end EtcdGrove
end Perennial
