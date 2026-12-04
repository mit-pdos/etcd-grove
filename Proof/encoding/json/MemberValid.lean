/-
**`Valid` (`membership.memValid`) and the codec's `jsonValid` agree** on bytes of a Go slice (pure): what the
encoding/json model's routes into a `*Member` (`UnmarshalMemberPtrPtr`, `UnmarshalMembers`) need to match
`*Member`'s `JSONModelUnmarshal` (its branch on `Valid`) with the model's `unmarshalAt` (its branch on
`jsonValid`). A defs module (h18, 2026-12-04: `jsonValid_of_memValid` moved out of the proof module
`UnmarshalMemberPtrPtr`, the converse added).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.JsonDecMemberT
public import Net.Proof.models_lab.jsoncodec.Codec
public import Net.Proof.models_lab.jsoncodec.Scan.Bounds
public import Net.Proof.models_lab.jsoncodec.Scan.Idx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

/-- Bytes `Valid` accepts are valid to the codec's `jsonValid`. -/
theorem membership.jsonValid_of_memValid (bs : List w8) (h : membership.memValid bs)
    (hl : bs.length < 2 ^ 63) : models_lab.jsoncodec.jsonValid JsonScan.scanF bs := by
  obtain ⟨h1, h2⟩ := h
  have hle := JsonScan.scanL_le bs true
  have hu : uint.nat (W64 ((JsonScan.scanL bs true).2 : Int)) = (JsonScan.scanL bs true).2 := by word
  unfold models_lab.jsoncodec.jsonValid
  refine ⟨h1, ?_, ?_⟩
  · simp only [JsonScan.scanF]; rw [hu]; exact hle
  · simp only [JsonScan.scanF]; rw [hu]
    intro c hc
    unfold JsonScan.skipEnd at h2
    have hpre := List.takeWhile_prefix JsonScan.spB (l := bs.drop (JsonScan.scanL bs true).2)
    have heq : (bs.drop (JsonScan.scanL bs true).2).takeWhile JsonScan.spB =
        bs.drop (JsonScan.scanL bs true).2 :=
      hpre.eq_of_length (by rw [List.length_drop]; omega)
    rw [← heq] at hc
    have := JsonScan.mem_takeWhile' JsonScan.spB _ c hc
    revert this
    unfold models_lab.jsoncodec.spaceB JsonScan.spB
    intro this
    exact this
/-- `takeWhile` keeps a list all of whose elements satisfy the predicate. -/
theorem membership.takeWhile_all {p : w8 → Bool} : ∀ l : List w8, (∀ c ∈ l, p c = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons_of_pos (h a List.mem_cons_self),
      membership.takeWhile_all l (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- Bytes valid to the codec's `jsonValid` are bytes `Valid` accepts. -/
theorem membership.memValid_of_jsonValid (bs : List w8)
    (h : models_lab.jsoncodec.jsonValid JsonScan.scanF bs) (hl : bs.length < 2 ^ 63) :
    membership.memValid bs := by
  obtain ⟨h1, h2, h3⟩ := h
  have hle := JsonScan.scanL_le bs true
  have hu : uint.nat (W64 ((JsonScan.scanL bs true).2 : Int)) = (JsonScan.scanL bs true).2 := by word
  simp only [JsonScan.scanF] at h2 h3
  rw [hu] at h3
  refine ⟨h1, ?_⟩
  unfold JsonScan.skipEnd
  have heq : (bs.drop (JsonScan.scanL bs true).2).takeWhile JsonScan.spB =
      bs.drop (JsonScan.scanL bs true).2 := by
    apply membership.takeWhile_all
    intro c hc
    have := h3 c hc
    revert this
    unfold models_lab.jsoncodec.spaceB JsonScan.spB
    exact id
  rw [heq, List.length_drop]
  omega

end EtcdGrove
end Perennial
