/-
The pages `db.init()` writes and the slicing lemmas its proofs use (`DB__init.lean`, the crash-free proof;
`DB__initC.lean`, crash mode, B7): `initPages`, the first write's data, and how `ownSlice_slice` cuts a
16384-byte buffer. Moved out of `DB__init.lean` so that both proofs import them (import tiers).
-/
module

public import Proof.go_etcd_io.bbolt.Open.InitImage
public import Proof.go_etcd_io.bbolt.internal.common.Lemmas.Bytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section lemmas
variable [GooseExts]

/-- The first write's data: the meta slots zero, then the freelist and root pages. -/
def initPages : List w8 := List.replicate 8192 (W8 0) ++ (emptyPg 2 (W16 16) ++ emptyPg 3 (W16 2))

theorem initPages_length : initPages.length = 16384 := by
  simp only [initPages, List.length_append, List.length_replicate, emptyPg_length]

omit [GooseExts] in
/-- A 16384-byte list's halves, as `ownSlice_slice` cuts it at 8192. -/
theorem halves_parts (l1 l2 : List w8) (h1 : l1.length = 8192) (h2 : l2.length = 8192) :
    (l1 ++ l2).take (sint.nat (W64 8192)) = l1 ∧
      subslice (sint.nat (W64 8192)) (sint.nat (W64 16384)) (l1 ++ l2) = l2 ∧
      (l1 ++ l2).drop (sint.nat (W64 16384)) = [] := by
  have hl : (l1 ++ l2).length = 16384 := by simp only [List.length_append, h1, h2]
  rw [show sint.nat (W64 8192) = 8192 from rfl, show sint.nat (W64 16384) = 16384 from rfl]
  refine ⟨List.take_left' h1, ?_, List.drop_of_length_le (by omega)⟩
  unfold subslice
  rw [List.take_of_length_le (by omega), List.drop_left' h1]

omit [GooseExts] in
theorem copy_result (E : List w8) (hE : E.length = 8192) :
    E.take (List.replicate 8192 (W8 0)).length ++ (List.replicate 8192 (W8 0)).drop E.length = E := by
  rw [List.length_replicate, List.drop_replicate, hE, Nat.sub_self, List.replicate_zero,
    List.append_nil, ← hE, List.take_length]


omit [GooseExts] in
/-- A 16384-byte list's first half, as `ownSlice_slice` cuts it at `[0, 8192)`. -/
theorem first_half (l1 l2 : List w8) (h1 : l1.length = 8192) :
    (l1 ++ l2).take (sint.nat (W64 0)) = [] ∧
      subslice (sint.nat (W64 0)) (sint.nat (W64 8192)) (l1 ++ l2) = l1 := by
  rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (W64 8192) = 8192 from rfl]
  refine ⟨List.take_zero, ?_⟩
  unfold subslice
  rw [List.drop_zero, List.take_left' h1]


end lemmas

end bbolt
end EtcdGrove
end Perennial
