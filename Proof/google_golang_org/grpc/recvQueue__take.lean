/-
The proof of `grpc.recvQueue.take` (`Spec/google_golang_org/grpc/recvQueue__take.lean`).
-/
module

public import Spec.google_golang_org.grpc.recvQueue__take
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.recvQueue.take.wp_proof (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    grpc.recvQueue.take.spec (GF := GF) (hG := hG) := by
  intro q I Q
  wp_start as ⟨#Hq, HU⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isRecvQueue at Hq
  (try wp_auto)
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  icases Hq with ⟨%γHq, #Hq⟩
  wp_apply wp_Lock $$ [$Hq] as ⟨Hlk, HR⟩
  iunfold recvQueueLockInv at HR
  iNamed HR
  ihave %Hl := ownSlice_len $$ Hsl
  wp_auto
  wp_if_destruct
  · -- empty: the signal channel, the update given back
    icases ownBroadcastChan_open _ _ _ _ $$ Hbc with ⟨%γi, #Hint, Hpend⟩
    ihave Hbc := ownBroadcastChan_close ch γ iprop(True) .Pending γi $$ [Hpend]
    · iframe #; iexact Hpend
    ihave #Hsig := ownBroadcastChan_close ch γ iprop(True) .Unknown γi $$ []
    · iframe #
    wp_apply wp_Unlock $$ [$Hq $Hlk Hitems Hsl Hcap Hsignal Hbc HI]
    · inext
      iunfold recvQueueLockInv
      iexists sl, items, ch, γ
      simp only [named]
      iframe
    try wp_auto
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iframe HU
    iunfold recvSignal
    iexists γ
    iexact Hsig
  · -- the first item
    obtain ⟨m0, rest, rfl⟩ : ∃ m0 rest, items = m0 :: rest := by
      rcases items with _ | ⟨m0, rest⟩
      · exfalso; apply Hif
        obtain ⟨h1, h2⟩ := Hl
        have h3 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
        simp only [List.length_nil] at h1
        word
      · exact ⟨m0, rest, rfl⟩
    have hlen : sint.Z sl.len = (rest.length + 1 : Nat) := by
      obtain ⟨h1, h2⟩ := Hl
      have h3 : sint.nat sl.len = (sint.Z sl.len).toNat := rfl
      simp only [List.length_cons] at h1
      omega
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := ⟨by decide, by
      rw [hlen]; have : sint.Z (W64 0) = 0 := by decide
      omega⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) (m0 :: rest) (DFrac.own 1) m0 (by decide)
      $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    try wp_auto
    cases herr : m0.err' with
    | nil =>
      -- a message: removed from the queue
      ihave %Hcw := ownSliceCap_wf $$ Hcap
      wp_auto
      have h1 : sint.Z (W64 1) = 1 := by decide
      have hb1 : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z sl.len ∧
          sint.Z sl.len ≤ sint.Z sl.cap := ⟨by decide, by rw [h1, hlen]; omega, by omega⟩
      simp only [hb1, _root_.and_self, ↓reduceIte]
      wp_auto
      icases (ownSlice_split_all (W64 1) sl _ (m0 :: rest) ⟨by decide, by rw [h1, hlen]; omega⟩).1
        $$ Hsl with ⟨-, Hsl⟩
      ihave Hcap := (ownSliceCap_slice sl (W64 1) _ ⟨by decide, by rw [h1, hlen]; omega, by omega⟩).1
        $$ Hcap
      imod HU $$ HI with ⟨HI, HQ⟩
      have hr : recvTakeRest m0 rest = rest := by simp [recvTakeRest, herr]
      have hd : (m0 :: rest).drop (sint.nat (W64 1)) = rest := rfl
      rw [hr, hd]
      wp_apply wp_Unlock $$ [$Hq $Hlk Hitems Hsl Hcap Hsignal Hbc HI]
      · inext
        iunfold recvQueueLockInv
        iexists slice.slice sl google_golang_org.grpc.recvMsg (W64 1) sl.len, rest, ch, γ
        simp only [named]
        iframe
      try wp_auto
      iapply HΦ
      ileft
      iframe HQ
      ipureintro; rfl
    | ok e =>
      -- the stream's end: kept
      wp_auto
      imod HU $$ HI with ⟨HI, HQ⟩
      have hr : recvTakeRest m0 rest = m0 :: rest := by
        simp [recvTakeRest, herr]
      rw [hr]
      try wp_auto
      wp_apply wp_Unlock $$ [$Hq $Hlk Hitems Hsl Hcap Hsignal Hbc HI]
      · inext
        iunfold recvQueueLockInv
        iexists sl, m0 :: rest, ch, γ
        simp only [named]
        iframe
      try wp_auto
      iapply HΦ
      ileft
      iframe HQ
      ipureintro; rfl

end proof

end EtcdGrove
end Perennial
