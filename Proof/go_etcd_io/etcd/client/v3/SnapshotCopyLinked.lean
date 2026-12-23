/- Copy the actual snapshot reader into an empty file. The terminal stream,
its received prefix, and the resulting size are learned from the EOF receipt.
The metadata test and the file-size test play different roles. -/
module

public import Proof.io.CopyToFileLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotPublishLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs EtcdPb io.PipeExact
open _root_.Perennial.go_etcd_io.etcd.client.v3 (snapshotReadCloser)

variable [GooseExts]

/-- A completely delivered trailer has zero RemainingBytes. An earlier data
frame can also have zero remaining, but ends on a sector boundary. -/
def FinalCount (xs : List SnapshotRespC) : Prop :=
  ∀ c, xs.getLast? = some c → c.remainingBytes = W64 0

/-- Once the final count is known, the byte-count test in hasChecksum
is equivalent to having received an accepted image with its digest. -/
theorem Saved.checksum_iff {accept : Data → Nat → Prop} {digest : List w8 → List w8}
    {xs : List SnapshotRespC} {n : w64} (hs : Saved accept digest xs)
    (hn : sint.Z n = (payload xs).length) (hz : FinalCount xs) :
    sint.Z n % 512 = 32 ↔
      ∃ D txid, accept D txid ∧ RestoreInput D txid digest (payload xs) := by
  rw [hn]
  constructor
  · intro h
    exact hs.restore hz (by omega)
  · rintro ⟨_, _, _, hi⟩
    have hm := hi.hasChecksum
    omega

variable [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The file and the receive history agree even for an empty or incomplete
transfer. EOF alone does not imply that a trailer was received. -/
def copyResult (bf : Loc) (i : Ino) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (n : w64) (err : GoInterface)
    (finish : Completion GF := none) :
    IProp GF :=
  iprop((∃ (γ : StreamNames) (xs : List SnapshotRespC) (eof : GoInterface),
    ⌜err = interface.nil ∧ sint.Z n = (payload xs).length ∧ Saved accept digest xs⌝ ∗
    eofIs eof ∗ recvEndWith finish γ E xs eof ∗ os.ownOff bf (W64 (payload xs).length) ∗
    io.copyDst i (· = payload xs) ∗
    ⌜FinalCount xs → (sint.Z n % 512 = 32 ↔
      ∃ D txid, accept D txid ∧ RestoreInput D txid digest (payload xs))⌝) ∨
    (⌜err ≠ interface.nil⌝ ∗ fmtErrorOkOrNil err ∗ ∃ o, os.ownOff bf o ∗ trFile i False))

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- A client status error can be formatted by SaveWithVersion. -/
theorem statusErrOk_format (err : GoInterface) :
    go_etcd_io.etcd.cache.v3.statusErrOk (GF := GF) err ⊢ fmtErrorOkOrNil err := by
  iintro #H
  ihave #Hs := go_etcd_io.etcd.cache.v3.errStrOk_of_statusErrOk err $$ H
  cases err with
  | nil => unfold fmtErrorOkOrNil; itrivial
  | ok e =>
    iunfold go_etcd_io.etcd.cache.v3.errStrOk at Hs
    ihave ⟨#HM, %hF⟩ := Hs $$ %e %rfl
    unfold fmtErrorOkOrNil fmtErrorOk
    isplitr
    · ipureintro; exact hF
    rw [show fmt.stringMethodSpec e go!"Error" = go_etcd_io.etcd.cache.v3.errorStringSpec e
        from rfl]
    iexact HM

omit [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
theorem onEOF_format (P : IProp GF) (err : GoInterface) : onEOF P err ⊢ fmtErrorOkOrNil err := by
  unfold onEOF
  iintro ⟨#H, -⟩
  iapply statusErrOk_format err $$ H

variable [go_etcd_io.etcd.client.v3.Assumptions]

omit [Fs.FsSemOk] in
/-- Consume the receipt at the EOF actually observed by the copy loop. -/
theorem copyResult_of_receipt (bf : Loc) (i : Ino) (E : GoInterface → IProp GF)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) (π : Names) (δ : GName)
    (n : w64) (err : GoInterface)
    (finish : Completion GF := none) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗ boundPipe δ π ∗
      io.streamCopied bf i (reader π iprop(True) (2 ^ 63) (fun _ => True))
        (fun _ => onEOF (receipt δ E accept digest finish)) n err ⊢
      |={⊤}=> copyResult bf i E accept digest n err finish := by
  iintro ⟨#Hio, #Hname, Hres⟩
  iunfold io.streamCopied at Hres
  icases Hres with (⟨%file, %h, Ho, Hd, Hr, %e, #Heof, #Herr⟩ | Hfail)
  · ihave #Hend : eofIs (GF := GF) e $$ []
    · unfold eofIs; iexact Heof
    imod receipt_agree (finish := finish) δ E accept digest π iprop(True) file e
      $$ Hio Hname Hend Herr Hr with ⟨-, %γ, %xs, #Hrecv, %hs⟩
    obtain ⟨rfl, hs⟩ := hs
    imodintro
    unfold copyResult
    ileft
    iexists γ, xs, e
    iframe Hend Hrecv Ho Hd
    ipureintro
    exact ⟨⟨h.1, h.2, hs⟩, hs.checksum_iff h.2⟩
  imodintro
  unfold copyResult
  iright; iexact Hfail

/-- The client returns the wrapper pointer used as src here. Its dynamic type
forces os.File.ReadFrom to use the generic copy loop. -/
theorem wp_copy_snapshot [os.Assumptions] [go.BasicIntoValInj]
    (bf : Loc) (fdd : w64) (nd : GoString) (dd : OsFd) (rc : Loc)
    (E : GoInterface → IProp GF) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (π : Names) (δ : GName) (hfdd : 0 ≤ fdd.toInt) (hwr : dd.writable = true)
    (finish : Completion GF := none) :
  {{ osInv (GF := GF) ∗ isPkgInit (PROP := IProp GF) pkg_id.os ∗
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      os.ownOff bf (W64 0) ∗ trFile dd.ino True ∗ boundPipe δ π ∗
      io.readerStream ⟨go.GoType.PointerType snapshotReadCloser.ty, #rc⟩
        (reader π iprop(True) (2 ^ 63) (fun _ => True)) (fun _ => onEOF (receipt δ E accept digest finish)) ∗
      reader π iprop(True) (2 ^ 63) (fun _ => True) [] }}
    (App (App (Val (@! _root_.Perennial.io.Copy))
      (Val #(interface.mkOk (go.GoType.PointerType os.File.ty) #bf)))
      (Val #(interface.mkOk (go.GoType.PointerType snapshotReadCloser.ty) #rc)))
  {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      os.ownFile bf fdd nd (DFrac.own 1) ∗ osFd fdd (DFrac.own 1) dd ∗
      copyResult bf dd.ino E accept digest n err finish }} := by
  iintro %Φ ⟨#Hinv, #Hos, Hbf, Hfd, Ho, Htr, #Hname, #Hread, Hr⟩ HΦ
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  iapply wp_fupd
  wp_apply (io.Copy.wp_proofToFile bf fdd nd dd ⟨go.GoType.PointerType snapshotReadCloser.ty, #rc⟩
    (reader π iprop(True) (2 ^ 63) (fun _ => True)) (fun _ => onEOF (receipt δ E accept digest finish))
    (fun _ e => onEOF_format _ e) hfdd hwr (by go_type_set)
    (by dsimp only; unfold snapshotReadCloser.ty _root_.Perennial.io.LimitedReader.ty; intro h; cases h)
    (by go_type_set)) $$ [$Hinv $Hos $Hbf $Hfd $Ho $Htr $Hread $Hr]
    as %n %err ⟨Hbf, Hfd, Hres⟩
  imod copyResult_of_receipt (finish := finish) bf dd.ino E accept digest π δ n err $$ [$Hio $Hname $Hres] with Hres
  imodintro
  iapply HΦ
  iframe Hbf Hfd Hres

end Perennial.EtcdGrove.backend.SnapshotPipe
