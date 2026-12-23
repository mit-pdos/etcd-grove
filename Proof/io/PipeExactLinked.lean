/- The two ends of a measured pipe, linked to the Go constructor and methods. -/
module

public import Proof.io.PipeNewExact
public import Proof.io.ReadFull
public import Proof.io.PipeCloseExact
public import Proof.io.PipeWriteExact
public import Proof.io.PipeReadExact

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open _root_.Perennial.io (PipeReader PipeWriter)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

/-- CloseWithError takes the evidence that the opposite end needs for err. -/
def closeWith (i : GoInterfaceOk) (P : GoInterface → IProp GF) : IProp GF :=
  iprop(□ ∀ e : GoInterface, {{ P e }}
    (App (Val #(methods i.ty go!"CloseWithError" i.v)) (Val #e))
    {{ RET #GoInterface.nil; True }})

instance closeWith_persistent (i : GoInterfaceOk) (P : GoInterface → IProp GF) :
    Persistent (closeWith i P) := by unfold closeWith; infer_instance

/-- The writer can run immediately. After Size the reader deposits T and may
read or close. Every WriteTo return supplies T and ready via returned, so the
writer goroutine can close the snapshot before closing the pipe. -/
def ends (pr pw : Loc) (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (E F : GoInterface → IProp GF) : IProp GF :=
  let w : GoInterfaceOk := ⟨go.GoType.PointerType PipeWriter.ty, #pw⟩
  let r : GoInterfaceOk := ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
  iprop(io.writerOkLeIf w size (writer γ T) (broken γ T) E
      (fun bs => bs.length = size → image bs) ∗ writer γ T false [] ∗
    □ (ready γ T -∗ io.rcCloseOk (GoInterface.ok w) ∗ closeWith w (readErr F)) ∗
    io.readerStream r (reader γ T size image) (fun _ => F) ∗
    (T ={⊤}=∗ reader γ T size image [] ∗ io.rcCloseOk (GoInterface.ok r) ∗
      closeWith r (fun e => iprop(⌜e = GoInterface.nil⌝ ∨ □ writeErr E e))))

theorem wp_pipe_exact (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (E F : GoInterface → IProp GF) (hs : 0 < size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ defaults E F }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw); ∃ γ, ends pr pw γ T size image E F }} := by
  iintro %Φ ⟨#Hio, #Hdefaults⟩ HΦ
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iapply wp_fupd
  wp_apply Pipe.wp_proofExact T size image (fun p => errors p E F) hs as %pr %pw
    ⟨%γ, %heq, #Hchannels, #Hmu, Hfresh, Hw, Hdeposit⟩
  iunfold freshClose at Hfresh
  icases Hfresh with ⟨%dc, %γd, Hrerr, Hwerr, Ho, #Hdone, Hpending⟩
  let p := innerPipe pr
  imod init_closeState p γ T E F dc γd
    $$ [$Hsync $Hdefaults $Hrerr $Hwerr $Ho $Hdone $Hpending] with #Hclose
  ihave #Hwrite : writeSide p γ T size image (errors p E F) E $$ []
  · unfold writeSide writeCloseSpec
    iframe Hchannels Hmu
    imodintro
    iapply pipe.writeCloseError.wp_proofExact p E F
  ihave #Hread : readError p (errors p E F) F $$ []
  · unfold readError
    imodintro
    iapply pipe.readCloseError.wp_proofExact p E F
  ihave #Hstream := PipeReader.Read.wp_proofExact pr γ T size image (errors p E F) F $$ [$Hchannels $Hread]
  unfold p innerPipe at *
  subst pr
  imodintro
  iapply HΦ
  iexists γ
  unfold ends
  isplitr
  · iapply PipeWriter.Write.wp_proofExact $$ [$Hio $Hwrite]
  iframe Hw Hstream
  isplitr
  · iintro !> #Hi
    isplitr
    · unfold io.rcCloseOk
      iexists ⟨go.GoType.PointerType PipeWriter.ty, #pw⟩
      isplitr
      · ipureintro; rfl
      iintro !> %Ψ !> - HΨ
      wp_apply PipeWriter.Close.wp_proofExact pw γ T E F $$ [$Hclose $Hi]
      iapply HΨ; ipureintro; rfl
    unfold closeWith
    iintro !> %e %Ψ !> He HΨ
    iapply PipeWriter.CloseWithError.wp_proofExact pw γ T E F e $$ [$Hclose $Hi $He] HΨ
  iintro HT
  imod Hdeposit $$ HT with Hr
  ihave #Hi : ready γ T $$ [Hr]
  · iunfold reader at Hr
    icases Hr with ⟨-, $, -⟩
  imodintro
  iframe Hr
  isplitr
  · iapply reader_close_ok $$ [$Hclose $Hi]
  unfold closeWith
  iintro !> %e %Ψ !> He HΨ
  iapply PipeReader.CloseWithError.wp_proofExact _ γ T E F e $$ [$Hclose $Hi $He] HΨ

/-- The maintenance handler uses io's own initialized EOF and closed-pipe errors. -/
theorem wp_pipe_snapshot (T : IProp GF) (size : Nat) (image : List w8 → Prop) (hs : 0 < size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw);
      ∃ γ, ends pr pw γ T size image http.errStrOk http.errStrOk }} := by
  iintro %Φ #Hio HΦ
  ihave #Hdefaults := defaults_errStrOk $$ Hio
  iapply wp_pipe_exact T size image _ _ hs $$ [$Hio $Hdefaults] HΦ

/-- One ReadFull in the maintenance loop. Reaching the recorded size gives the
image even if ReadFull returns ErrUnexpectedEOF on a short final buffer. -/
theorem wp_readFull (pr : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (E : GoInterface → IProp GF)
    (bs : List w8) (b : GoSlice) (xs : List w8) (eof ueof : GoInterface)
    (hsize : size + xs.length < 2 ^ 62) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
        globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof ∗
        io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
          (reader γ T size image) (fun _ => E) ∗
        reader γ T size image bs ∗ b ↦* xs }}
      (App (App (Val (@! _root_.Perennial.io.ReadFull))
        (Val #(interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr)))
        (Val #b))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
        bs.length + ys.length ≤ size ∧ (size ≤ bs.length + ys.length → image (bs ++ ys))⌝ ∗
        io.readFullRes (fun _ => E) eof ueof bs ys xs.length err ∗
        b ↦* (ys ++ xs.drop ys.length) ∗ reader γ T size image (bs ++ ys) }} := by
  iintro %Φ ⟨#Hinit, #Heof, #Hueof, #Hs, Hr, Hb⟩ HΦ
  ihave %h := reader_bound γ T size image bs $$ Hr
  ihave Hread := io.ReadFull.wp_proof _ _ _ bs b xs eof ueof $$ Hs
  iapply Hread $$ [Hr Hb]
  · iframe Hinit Heof Hueof Hr Hb
    ipureintro; omega
  inext
  iintro %n %err ⟨%ys, %hy, #Hres, Hb, Hr⟩
  ihave %h' := reader_bound γ T size image (bs ++ ys) $$ Hr
  iapply HΦ
  iexists ys
  iframe Hres Hb Hr
  ipureintro
  rw [List.length_append] at h'
  exact ⟨hy.1, hy.2, h'⟩

end Perennial.EtcdGrove.io.PipeExact
