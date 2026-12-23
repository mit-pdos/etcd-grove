/- The synchronous writer in io/pipe.go. The slice suffix stays on loan until
the count on rdCh arrives. The deferred unlock runs even on an early return. -/
module

public import Proof.io.PipeChannels
public import Perennial.Proof.sync.Link

@[expose] public section

set_option maxHeartbeats 5000000

noncomputable section

namespace Perennial.EtcdGrove.io.PipeExact

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [_root_.Perennial.io.Assumptions]

def writeCloseSpec (p : Loc) (D : IProp GF) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(□ {{ D }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.io.pipe.ty @!! go!"writeCloseError")) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜e ≠ GoInterface.nil⌝ ∗ fmtErrorOkOrNil e ∗ E e }})

def writeSide (p : Loc) (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (D : IProp GF) (E : GoInterface → IProp GF) : IProp GF :=
  iprop(channels p γ T size image D ∗ writeCloseSpec p D E ∗
    ∃ γm, sync.isMutex γm (structFieldRef _root_.Perennial.io.pipe go!"wrMu" p) iprop(True))

instance writeSide_persistent (p : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (D : IProp GF) (E : GoInterface → IProp GF) :
    Persistent (writeSide p γ T size image D E) := by
  unfold writeSide writeCloseSpec
  infer_instance

def writePost (γ : Names) (T : IProp GF) (E : GoInterface → IProp GF)
    (sl : GoSlice) (dq : DFrac) (xs bs : List w8) (n : w64) (err : GoInterface) : IProp GF :=
  iprop(∃ k : Nat, sl ↦*{dq} xs ∗ writer γ T true (bs ++ xs.take k) ∗
    ⌜sint.Z n = k ∧ k ≤ xs.length ∧ (err = GoInterface.nil → k = xs.length)⌝ ∗
    (⌜err = GoInterface.nil⌝ ∨ (fmtErrorOkOrNil err ∗ E err)))

theorem pipe.write.wp_proofExact (p : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (D : IProp GF) (E : GoInterface → IProp GF)
    (sl : GoSlice) (dq : DFrac) (xs bs : List w8) (c : Bool)
    (h : offered size image (bs ++ xs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ writeSide p γ T size image D E ∗
       sl ↦*{dq} xs ∗ writer γ T c bs }}
      (App (Val (p @!! go.GoType.PointerType _root_.Perennial.io.pipe.ty @!! go!"write")) (Val #sl))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); writePost γ T E sl dq xs bs n err }} := by
  wp_start as ⟨#Hs, Hsl, Hwr⟩
  iunfold writeSide at Hs
  iunfold writeCloseSpec at Hs
  icases Hs with ⟨#Hch, #Herr, %γm, #Hmu⟩
  iunfold channels at Hch
  icases Hch with ⟨%wr, %rd, %done, %γw, %γr, %γd, #Hfw, #Hfr, #Hfd, #Hw, #Hr, #Hd⟩
  wp_auto
  wp_apply +noauto wp_with_defer as %defer defer
  wp_auto_lc 1
  wp_apply_core chan.wp_select_nonblocking
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.nonblockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, done, γd
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hd
      iapply blocking_rcv_implies_nonblocking
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hd
      iintro ⟨#Hready, -⟩
      icases Hready with ⟨#Hi, #HD⟩
      wp_auto
      imod writer_done γ T c bs $$ Hlc1 Hwr Hi with Hwr
      wp_apply Herr $$ HD as %e ⟨%he, Hfmt, HE⟩
      iapply HΦ
      unfold writePost
      iexists 0
      simp only [List.take_zero, List.append_nil]
      iframe Hsl Hwr
      isplitr
      · ipureintro; exact ⟨rfl, Nat.zero_le _, fun he' => (he he').elim⟩
      iright; iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial
  wp_auto
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hown, -⟩
  ihave %hsl := ownSlice_len $$ Hsl
  iclear Hlc1
  ihave HI : iprop(∃ (flag took : Bool) (m : w64) (s : GoSlice) (ys zs : List w8),
      "once" ∷ once_ptr ↦ flag ∗ "n" ∷ n_ptr ↦ m ∗ "b" ∷ b_ptr ↦ s ∗
      "Hs" ∷ s ↦*{dq} zs ∗ "Hback" ∷ (s ↦*{dq} zs -∗ sl ↦*{dq} xs) ∗
      "Hwr" ∷ writer γ T took (bs ++ ys) ∗
      "%Hinv" ∷ ⌜xs = ys ++ zs ∧ sint.Z m = ys.length ∧ (flag = false → took = true)⌝)
      $$ [once n b Hsl Hwr]
  · iexists true, c, W64 0, sl, [], xs
    simp only [named, List.append_nil]
    iframe
    isplitl []
    · iintro H; iexact H
    ipureintro; exact ⟨rfl, rfl, by simp⟩
  wp_for HI
  iapply (wp_wand_r (Φ := fun v => iprop(⌜v = #(flag || decide (sint.Z (W64 0) < sint.Z s.len))⌝ ∗ b_ptr ↦ s)))
  isplitl [b]
  · cases flag <;> wp_auto <;> iframe b <;> ipureintro <;> rfl
  iintro %v ⟨%hv, b⟩
  subst hv
  ihave %hs := ownSlice_len $$ Hs
  obtain ⟨hxs, hm, htook⟩ := Hinv
  have hlen : xs.length = ys.length + zs.length := by rw [hxs, List.length_append]
  by_cases hgo : (flag || decide (sint.Z (W64 0) < sint.Z s.len)) = true
  · rw [hgo]
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto_lc 3
    have ho : offered size image (bs ++ ys ++ zs) := by rw [List.append_assoc, ← hxs]; exact h
    imod send_offer γ T size image took (bs ++ ys) zs s dq ho $$ Hwr Hs with ⟨Ho, Hl, Ht⟩
    wp_apply_core chan.wp_select_blocking
    iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.blockingClausePre]
      iexists GoSlice, inferInstance, inferInstance, inferInstance, inferInstance, wr, γw, s
      isplitr
      · ipureintro; exact ⟨rfl, rfl⟩
      isplitr
      · iunfold isHandshake at Hw
        icases Hw with ⟨$, -⟩
      iapply handshake_send_au γw wr s (offer γ size image) iprop(True)
        $$ [$Hlc1 $Hlc2 $Hlc3] Hw Ho
      inext
      iintro -
      wp_auto
      wp_apply wp_receive_ack γ T took (bs ++ ys) zs s dq rd γr $$ [$Hr $Ht $Hl] as %nw
        ⟨%k, %hk, Hs, Hwr⟩
      ihave %hwf := ownSlice_wf $$ Hs
      have hb : 0 ≤ sint.Z nw ∧ sint.Z nw ≤ sint.Z s.len := by word
      rw [ite_eq_left ⟨hb.1, hb.2, hwf.2⟩]
      wp_auto
      wp_for_post
      iframe HΦ err p Hown defer
      iexists false, true, m + nw, (slice.slice s w8 nw s.len), ys ++ zs.take k, zs.drop k
      simp only [named, ← List.append_assoc]
      have hsplit := ownSlice_split_all (GF := GF) nw s dq zs hb
      rw [show sint.nat nw = k by word] at hsplit
      icases hsplit.1 $$ Hs with ⟨Hpre, Htail⟩
      iframe once n b Htail Hwr
      isplitl [Hback Hpre]
      · iintro Htail
        iapply Hback
        iapply hsplit.2 $$ [$Hpre $Htail]
      ipureintro
      refine ⟨by rw [List.append_assoc, List.take_append_drop, ← hxs], ?_, by simp⟩
      rw [List.length_append, List.length_take, Nat.min_eq_left hk.2]
      word
    iapply BigAndL.bigAndL_cons.2
    isplit
    · dsimp only [chan.blockingClausePre]
      iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, done, γd
      isplitr
      · ipureintro; rfl
      isplitr
      · iapply ownBroadcastChan_is_chan $$ Hd
      iapply broadcast_chan_receive _ _ _ _ _ $$ Hd
      iintro ⟨#Hready, -⟩
      icases Hready with ⟨#Hi, #HD⟩
      wp_auto
      imod cancel_offer γ T size image took (bs ++ ys) zs s dq $$ Hlc1 Hi Ho Hl Ht with ⟨Hs, Hwr⟩
      wp_apply Herr $$ HD as %e ⟨%he, Hfmt, HE⟩
      wp_for_post
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hown]
      · inext; itrivial
      iapply HΦ
      unfold writePost
      iexists ys.length
      have htake : xs.take ys.length = ys := by rw [hxs, List.take_left]
      rw [htake]
      ihave Hsl := Hback $$ Hs
      iframe Hsl Hwr
      isplitr
      · ipureintro; exact ⟨hm, by omega, fun he' => (he he').elim⟩
      iright; iframe
    iapply BigAndL.bigAndL_nil.2
    itrivial
  rw [Bool.eq_false_iff.mpr hgo]
  rw [ite_eq_right (by simp; intro hf; cases go.intoVal_inj hf), ite_eq_left (by simp)]
  wp_auto
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hown]
  · inext; itrivial
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgo
  have hz : zs = [] := List.length_eq_zero_iff.mp (by word)
  have hys : xs = ys := by rw [hxs, hz, List.append_nil]
  have hc := htook (Bool.eq_false_iff.mpr hgo.1)
  subst took
  ihave Hsl := Hback $$ Hs
  iapply HΦ
  unfold writePost
  iexists xs.length
  rw [List.take_length, hys] at *
  iframe Hsl Hwr
  isplitr
  · ipureintro; exact ⟨hm, Nat.le_refl _, fun _ => rfl⟩
  ileft; ipureintro; rfl

omit [_root_.Perennial.io.Assumptions] in
/-- Reunite both halves of a prepared offer before entering the method.
The loop lends the slice only after passing the initial done check. -/
theorem withdraw_offer (γ : Names) (T : IProp GF) (size : Nat) (image : List w8 → Prop)
    (c : Bool) (bs xs : List w8) (sl : GoSlice) (dq : DFrac) :
    offer γ size image sl ∗ lent γ bs xs sl dq ∗ handover γ T c ⊢
      sl ↦*{dq} xs ∗ writer γ T c bs := by
  unfold offer lent writer idle
  iintro ⟨⟨%out, %chunk, %d, Hb, Hl', Hp, -⟩, Hl, Ht⟩
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hl Hl'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -, rfl⟩ := he
  iframe Hp Hb Ht
  iexists _
  iapply (ghostVar_split_half γ.loan 1 _).2 $$ [$Hl $Hl']

/-- The public method passes the caller's bytes to the writer embedded in the pipe. -/
theorem PipeWriter.Write.wp_proofExact (pw : Loc) (γ : Names) (T : IProp GF) (size : Nat)
    (image : List w8 → Prop) (D : IProp GF) (E : GoInterface → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.io ∗
      writeSide (structFieldRef _root_.Perennial.io.PipeReader go!"pipe"
        (structFieldRef _root_.Perennial.io.PipeWriter go!"r" pw)) γ T size image D E ⊢
    io.writerOkLeIf ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
      size (writer γ T) (broken γ T) E (fun bs => bs.length = size → image bs) := by
  iintro ⟨#Hio, #Hside⟩
  iapply writer_ok γ T size image _ E
  iintro !> %sl %dq %xs %bs %c %h
  dsimp only
  wp_start as Hpre
  icases withdraw_offer γ T size image c bs xs sl dq $$ Hpre with ⟨Hsl, Hwr⟩
  wp_auto
  wp_apply pipe.write.wp_proofExact _ γ T size image D E sl dq xs bs c h
    $$ [$Hio $Hside $Hsl $Hwr] as %n %err Hpost
  iapply HΦ
  iunfold writePost at Hpost
  iexact Hpost

end Perennial.EtcdGrove.io.PipeExact
