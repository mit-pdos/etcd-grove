/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/appendEntry.lean` (R3-38).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.appendEntry

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs WalEnc WalFs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

private theorem aeEnts_len (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) :
    walEntsIn P esL es ⊢ ⌜esL.length = es.length⌝ := by
  unfold walEntsIn; exact BigSepL2.bigSepL2_length

private theorem aeEnts_take (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) (n : Nat) :
    walEntsIn P esL es ⊢ walEntsIn P (esL.take n) (es.take n) := by
  iintro H
  ihave %hl := aeEnts_len P esL es $$ H
  unfold walEntsIn
  rw [← List.take_append_drop n esL, ← List.take_append_drop n es]
  icases (BigSepL2.bigSepL2_append (Φ := fun _ l e => P.entIn l e)
    (Or.inl (by simp [List.length_take, hl]))).1 $$ H with ⟨H, -⟩
  simp only [List.take_append_drop]
  iexact H

private theorem aeEnts_snoc (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) (l : Loc) (e : EntryM) :
    walEntsIn P esL es ∗ P.entIn l e ⊢ walEntsIn P (esL ++ [l]) (es ++ [e]) := by
  unfold walEntsIn; exact BigSepL2.bigSepL2_snoc.2

private theorem aeOff_nat (ei si : w64) (h : uint.nat si < uint.nat ei) :
    uint.nat (ei - si - W64 1) = uint.nat ei - uint.nat si - 1 := by
  word

theorem go_etcd_io.etcd.server.v3.storage.wal.appendEntry.wp_proof (P : WalPbIn GF)
    (wp_EntIndex : WalPbIn.GetIndexLaw (GF := GF) (hG := hG) P) :
    go_etcd_io.etcd.server.v3.storage.wal.appendEntry.spec (GF := GF) (hG := hG) P := by
  intro sl esL es disc si el e
  wp_start as ⟨Hs, Hcap, Hin, #Hel⟩
  ihave %hlE := aeEnts_len P esL es $$ Hin
  ihave %hlS := ownSlice_len (GF := GF) sl _ esL $$ Hs
  ihave %hcS := ownSliceCap_wf (GF := GF) (V := Loc) sl _ $$ Hcap
  wp_auto
  wp_apply wp_EntIndex el e $$ Hel
  wp_if_destruct
  · -- `e.GetIndex() <= si`: `ents[:0], false, true`
    have hle : uint.nat e.Index' ≤ uint.nat si := by word
    have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (W64 0) ∧
        sint.Z (W64 0) ≤ sint.Z sl.cap) := by
      refine ⟨by decide, Int.le_refl _, ?_⟩
      have : sint.Z (W64 0) = 0 := rfl
      omega
    simp only [hb]
    icases ownSlice_slice_with_cap (W64 0) (W64 0) sl esL ⟨by decide, Int.le_refl _, by
        have : sint.Z (W64 0) = 0 := rfl
        omega⟩ $$ [Hs Hcap] with ⟨-, Hs, Hcap⟩
    · iframe
    rw [show subslice (sint.nat (W64 0)) (sint.nat (W64 0)) esL = [] by simp [subslice]]
    (try wp_auto)
    iapply HΦ
    iexists [], []
    iframe
    isplitr
    · simp only [walEntsIn]; iapply (BigSepL2.bigSepL2_nil (PROP := IProp GF)).2; iempintro
    ipureintro
    simp [readEnt, hle]
  · have hlt : uint.nat si < uint.nat e.Index' := by word
    have hoff := aeOff_nat e.Index' si hlt
    wp_apply wp_EntIndex el e $$ Hel
    (try wp_auto)
    wp_if_destruct
    · -- `offset > len(ents)`: `ents, discarded, discarded`
      have h2 : ¬ uint.nat e.Index' - uint.nat si - 1 ≤ es.length := by
        have h1 : uint.Z sl.len < uint.Z (e.Index' - si - W64 1) := Hif
        rw [← hoff]; word
      have hn : ¬ uint.nat e.Index' ≤ uint.nat si := by omega
      (try wp_auto)
      iapply HΦ
      iexists esL, es
      iframe
      ipureintro
      cases disc <;> simp [readEnt, hn, h2]
    · -- `append(ents[:offset], e), discarded, true`
      have hoL : uint.nat (e.Index' - si - W64 1) ≤ esL.length := by
        have h1 : ¬ uint.Z sl.len < uint.Z (e.Index' - si - W64 1) := Hif
        word
      have hsZ : sint.Z (e.Index' - si - W64 1) ≤ sint.Z sl.len := by word
      have hb : (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (e.Index' - si - W64 1) ∧
          sint.Z (e.Index' - si - W64 1) ≤ sint.Z sl.cap) := by
        have : sint.Z (W64 0) = 0 := rfl
        refine ⟨by decide, ?_, by omega⟩
        rw [this]; word
      (try wp_auto)
      simp only [hb]
      icases ownSlice_slice_with_cap (W64 0) (e.Index' - si - W64 1) sl esL
          ⟨hb.1, hb.2.1, hsZ⟩ $$ [Hs Hcap] with ⟨-, Hs, Hcap⟩
      · iframe
      have hsub : subslice (sint.nat (W64 0)) (sint.nat (e.Index' - si - W64 1)) esL =
          esL.take (uint.nat e.Index' - uint.nat si - 1) := by
        have h0 : sint.nat (W64 0) = 0 := rfl
        have h1 : sint.nat (e.Index' - si - W64 1) = uint.nat e.Index' - uint.nat si - 1 := by
          rw [← hoff]; word
        rw [h0, h1]; simp [subslice]
      rw [hsub]
      ihave Hin' := aeEnts_take P esL es (uint.nat e.Index' - uint.nat si - 1) $$ Hin
      (try wp_auto)
      wp_apply wp_slice_literal (V := Loc) [el]
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, Hcl⟩
      wp_apply wp_slice_append $$ [Hs Hcap Hasl] as %sl' ⟨Hs, Hcap, -⟩
      · iframe
      (try wp_auto)
      ihave Hin2 := aeEnts_snoc P (esL.take (uint.nat e.Index' - uint.nat si - 1))
        (es.take (uint.nat e.Index' - uint.nat si - 1)) el e $$ [Hin']
      · iframe; iexact Hel
      iapply HΦ
      iexists _, _
      iframe
      ipureintro
      have hn : ¬ uint.nat e.Index' ≤ uint.nat si := by omega
      have h2 : uint.nat e.Index' - uint.nat si - 1 ≤ es.length := by omega
      simp [readEnt, hn, h2]

end proof

end EtcdGrove
end Perennial
