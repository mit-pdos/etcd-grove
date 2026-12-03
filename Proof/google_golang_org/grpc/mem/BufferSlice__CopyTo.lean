/-
Proof of `Spec/google_golang_org/grpc/mem/BufferSlice__CopyTo.lean` (grpc-mem stage 2, 2026-12-03): a range
loop `copy`ing each buffer's `ReadOnlyData` into `dst[off:]` (`Buffer.ReadOnlyData`'s spec at every
receiver); after the `i`-th buffer, `dst` holds the first `min(|F|, len dst)` bytes of the concatenation `F`
of the buffers so far.
-/
module

public import Spec.google_golang_org.grpc.mem.BufferSlice__CopyTo
public import Spec.google_golang_org.grpc.mem.Buffer__ReadOnlyData
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.mem.Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem grpc.mem.BufferSlice__CopyTo.wp_proof
    (wp_ROD : grpc.mem.Buffer__ReadOnlyData.spec (GF := GF) (hG := hG)) :
    grpc.mem.BufferSlice__CopyTo.spec (GF := GF) (hG := hG) := by
  intro s k cs dst ds
  wp_start as ⟨H, Hd⟩
  unfold grpc.mem.memSlice
  icases H with ⟨%bufs, %dq, Hs, %Hl, Hb⟩
  ihave %Hdl := ownSlice_len _ _ _ $$ Hd
  wp_auto
  ihave Hd : dst ↦* grpc.mem.copyToAfter ((cs.take 0).flatten) ds $$ [Hd]
  · simp only [List.take_zero, List.flatten_nil, grpc.mem.copyToAfter, List.take_nil, List.nil_append,
      List.length_nil, List.drop_zero]
    iexact Hd
  rw [show (W64 0 : w64) = W64 ((min ((cs.take 0).flatten.length) ds.length : Nat) : Int) by
    simp only [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_min]; rfl]
  wp_apply (grpc.mem.wp_slice_range_ro (V := GoInterface) _ s (bufs.map GoInterface.ok) dq _
    (fun i => iprop(∃ v : GoInterface, b_ptr ↦ v ∗ dst_ptr ↦ dst ∗
      off_ptr ↦ W64 ((min ((cs.take i).flatten.length) ds.length : Nat) : Int) ∗
      dst ↦* grpc.mem.copyToAfter ((cs.take i).flatten) ds ∗
      [∗list] j ↦ b ∈ bufs, grpc.mem.memBuf b k (cs.getD j [])))) $$ Hs [b dst off Hd Hb]
  · iexists _
    iframe
  · imodintro
    iintro %i %x %hx ⟨%v, b, Hdp, off, Hd, Hb⟩ Hs
    obtain ⟨bi, hbi, rfl⟩ := grpc.mem.getElem?_map_ok bufs i x hx
    have hi : i < bufs.length := (List.getElem?_eq_some_iff.1 hbi).1
    have hset : bufs.set i bi = bufs := by
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hbi; exact List.set_getElem_self _
    icases (BigSepL.bigSepL_lookup_acc hbi).1 $$ Hb with ⟨Hbi, Hback⟩
    have hc : i < cs.length := Hl ▸ hi
    have hF1 : (cs.take (i + 1)).flatten = (cs.take i).flatten ++ cs.getD i [] := by
      rw [List.take_add_one, List.flatten_append, List.getElem?_eq_getElem hc]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    rw [hF1]
    generalize (cs.take i).flatten = F
    generalize cs.getD i [] = c
    ihave %Hwf := ownSlice_wf _ _ _ $$ Hd
    have hDl := grpc.mem.copyToAfter_length F ds
    have hmL : min F.length ds.length ≤ ds.length := Nat.min_le_right _ _
    have hdz : sint.Z dst.len = ds.length := by word
    have hmz : sint.Z (W64 ((min F.length ds.length : Nat) : Int)) = min F.length ds.length := by word
    have hmn : sint.nat (W64 ((min F.length ds.length : Nat) : Int)) = min F.length ds.length := by word
    have hcond : 0 ≤ sint.Z (W64 ((min F.length ds.length : Nat) : Int)) ∧
        sint.Z (W64 ((min F.length ds.length : Nat) : Int)) ≤ sint.Z dst.len ∧
        sint.Z dst.len ≤ sint.Z dst.cap := ⟨by omega, by omega, Hwf.2⟩
    wp_auto
    simp only [hcond, and_self, ↓reduceIte]
    wp_auto
    wp_apply wp_ROD bi k c $$ Hbi as %sl ⟨%dq', Hsl, Hw⟩
    icases (ownSlice_split_all (V := w8) (W64 ((min F.length ds.length : Nat) : Int)) dst (DFrac.own 1)
      (grpc.mem.copyToAfter F ds) ⟨by omega, by omega⟩).1 $$ Hd with ⟨Hd1, Hd2⟩
    rw [hmn, grpc.mem.copyToAfter_take, grpc.mem.copyToAfter_drop]
    wp_apply wp_slice_copy_int (V := w8) _ _ sl c dq' $$ [Hd2 Hsl] as %n ⟨%Hn, Hd2, Hsl⟩
    · iframe
    ihave Hbi := Hw $$ Hsl
    ihave Hb := Hback $$ Hbi
    rw [hset]
    have h00 : sint.nat (W64 0) = 0 := by word
    ihave Hd := ownSlice_combine (V := w8) (W64 ((min F.length ds.length : Nat) : Int)) dst (DFrac.own 1)
      (F.take ds.length) _ (W64 0) dst.len ⟨by rw [hmn, List.length_take, Nat.min_comm, h00, Nat.sub_zero], by word, by word, by word⟩ $$ Hd1 Hd2
    ihave Hd := ownSlice_trivial_slice_2 (V := w8) dst _ _ $$ Hd
    rw [grpc.mem.copyToAfter_step]
    have hoff : W64 ((min F.length ds.length : Nat) : Int) + n =
        W64 ((min (F ++ c).length ds.length : Nat) : Int) := by
      rw [List.length_append]; simp only [List.length_drop] at Hn; word
    rw [hoff]
    isplitr
    · ipureintro; rfl
    iframe
  · iintro ⟨%v, b, Hdp, off, Hd, Hb⟩ Hs
    wp_auto
    rw [List.take_of_length_le (l := cs) (by rw [List.length_map]; omega)]
    have hmin : ((min cs.flatten.length ds.length : Nat) : Int) =
        min (cs.flatten.length : Int) (ds.length : Int) := by omega
    rw [hmin]
    iapply HΦ
    iframe
    ipureintro; exact Hl

end proof

end EtcdGrove
end Perennial
