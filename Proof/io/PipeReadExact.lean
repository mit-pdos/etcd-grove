/- The two selects in io.pipe.read and its public PipeReader.Read wrapper. -/
module

public import Proof.io.PipeChannels
public import Proof.io.ReaderStream
public import Proof.io.ExactReader

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

/-- What the reader requires of the close path after observing done. -/
def readError (p : Loc) (D : IProp GF) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(□ {{ D }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.io.pipe.ty @!! go!"readCloseError"))
      (Val #()))
    {{ (e : GoInterface), RET #e; io.errAt (fun _ => E) [] e }})

instance readError_persistent (p : Loc) (D : IProp GF) (E : GoInterface → IProp GF) :
    Persistent (readError p D E) := by
  unfold readError; infer_instance

set_option maxHeartbeats 3000000 in
/-- Either select may observe done. Only the wrCh branch advances the reader. -/
theorem pipe.read.wp_proofExact (p : Loc) (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (D : IProp GF) (E : GoInterface → IProp GF) (bs : List w8) (b : GoSlice) (xs : List w8) :
    {{ channels p γ T size image D ∗ readError p D E ∗ reader γ T size image bs ∗ b ↦* xs }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.io.pipe.ty @!! go!"read")) (Val #b))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
          (err ≠ GoInterface.nil → ys = [])⌝ ∗
        io.errAt (fun _ => E) (bs ++ ys) err ∗
        b ↦* (ys ++ xs.drop ys.length) ∗ reader γ T size image (bs ++ ys) }} := by
  wp_start as ⟨#Hch, #Herr, Hr, Hb⟩
  iunfold channels at Hch
  iunfold readError at Herr
  icases Hch with ⟨%wr, %rd, %done, %γw, %γr, %γd, #Hw, #Ha, #Hd, #Hwr, #Hrd, #Hdone⟩
  wp_auto_lc 2
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · simp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, done, γd
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hdone
      iapply blocking_rcv_implies_nonblocking
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hdone
      iintro ⟨#HQ, -⟩
      icases HQ with ⟨-, HD⟩
      wp_auto
      wp_apply Herr $$ HD as %err #He
      iapply HΦ
      iexists []
      simp only [List.append_nil, List.length_nil, List.drop_zero, List.nil_append]
      unfold io.errAt
      iframe Hb Hr He
      ipureintro; exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
    iapply BigAndL.bigAndL_nil.2
    itrivial
  wp_auto
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists GoSlice, inferInstance, inferInstance, inferInstance, inferInstance, wr, γw
    isplitr
    · ipureintro; rfl
    isplitr
    · iunfold isHandshake at Hwr
      icases Hwr with ⟨$, -⟩
    iapply handshake_receive_au γw wr (offer γ size image) iprop(True) _
      $$ [$Hlc1 $Hlc2] Hwr []
    · itrivial
    inext
    iintro %bw Ho
    wp_auto
    wp_apply wp_copy_offer γ T size image bs bw b xs $$ [$Hr $Ho $Hb] as %n ⟨%ys, %hy, Hb, Hr, Hack⟩
    wp_apply wp_send_ack γ T size image _ n rd γr $$ [$Hrd $Hr $Hack] as ⟨Hr, -⟩
    iapply HΦ
    iexists ys
    iframe Hb Hr
    isplitr
    · ipureintro; exact ⟨hy.1, hy.2.1, fun h => absurd rfl h⟩
    iapply io.errAt_nil
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, done, γd
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan _ _ _ _ $$ Hdone
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hdone
    iintro ⟨#HQ, -⟩
    icases HQ with ⟨-, HD⟩
    wp_auto
    wp_apply Herr $$ HD as %err #He
    iapply HΦ
    iexists []
    simp only [List.append_nil, List.length_nil, List.drop_zero, List.nil_append]
    unfold io.errAt
    iframe Hb Hr He
    ipureintro; exact ⟨rfl, Nat.zero_le _, fun _ => trivial⟩
  iapply BigAndL.bigAndL_nil.2
  itrivial

/-- PipeReader.Read uses the pipe embedded in the reader. The resulting stream
contract can be passed directly to ReadFull, retaining the prefix after an error. -/
theorem PipeReader.Read.wp_proofExact (pr : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (D : IProp GF) (E : GoInterface → IProp GF) :
    channels (structFieldRef _root_.Perennial.io.PipeReader go!"pipe" pr) γ T size image D ∗
      readError (structFieldRef _root_.Perennial.io.PipeReader go!"pipe" pr) D E ⊢
    io.exactStream ⟨go.GoType.PointerType _root_.Perennial.io.PipeReader.ty, #pr⟩
      (reader γ T size image) E := by
  iintro ⟨#Hch, #Herr⟩
  iunfold io.exactStream
  iintro !> %bs %b %xs
  dsimp only
  wp_start as ⟨Hr, Hb⟩
  wp_auto
  wp_apply pipe.read.wp_proofExact _ γ T size image D E bs b xs $$ [$Hch $Herr $Hr $Hb] as %n %err H
  iapply HΦ
  iexact H

end Perennial.EtcdGrove.io.PipeExact
