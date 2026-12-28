/- The three slices of a freshly merged request own disjoint heap cells.
Count them together while they are still owned in full, before weakening
their ownership to the fractions exposed by the public clone contract. -/
module
public import Perennial.Golang.Theory.SliceBounds
public import Proof.go_etcd_io.etcd.client.v3.KVRequestCodec

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy.cache
open Iris Iris.BI Iris.ProofMode BigSepL EtcdPb
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private def cells (xs : List w8) : IProp GF :=
  iprop(∃ f : Nat → Loc, [∗list] i ↦ v ∈ xs, heapPointsto (f i) (DFrac.own 1) (#v))

private theorem cells_of_slice (s : GoSlice) (xs : List w8) :
    (s ↦* xs : IProp GF) ⊢ cells xs := by
  rw [ownSlice_unseal]
  unfold ownSliceDef cells
  rw [typedPointsto_unseal]
  unfold typedPointstoWrap
  simp only [TypedPointsto.typedPointstoDef]
  iintro (%H | ⟨⟨⟨%_, He⟩, _⟩, %_⟩)
  · obtain ⟨_, rfl⟩ := H
    iexists (fun _ => null)
    iapply bigSepL_nil.2
    iempintro
  · iexists (fun i => arrayIndexRef w8 (i : Int) s.ptr)
    icases (bigSepL_mono_of_forall (PROP := IProp GF) (l := xs)
        (Φ := fun i v => typedPointsto (arrayIndexRef w8 (i : Int) s.ptr) v (DFrac.own 1))
        (Ψ := fun i v => heapPointsto (arrayIndexRef w8 (i : Int) s.ptr) (DFrac.own 1) (#v))
        (fun {_ x} => typedPointsto_split _ x _)) $$ He with He
    iexact He

omit [GooseSemantics] [go.Semantics] in
private theorem cells_append (xs ys : List w8) :
    cells (GF := GF) xs ⊢ cells ys -∗ cells (xs ++ ys) := by
  unfold cells
  induction xs with
  | nil => rw [List.nil_append]; iintro _ Hy; iexact Hy
  | cons x xs ih =>
    iintro ⟨%f, Hx⟩ Hy
    icases bigSepL_cons.1 $$ Hx with ⟨H0, Hx⟩
    ihave Hrest : cells (GF := GF) xs $$ [Hx]
    · unfold cells
      iexists (fun i => f (i + 1))
      iexact Hx
    iunfold cells at Hrest
    icases ih $$ Hrest Hy with ⟨%g, Hxy⟩
    iexists (fun n => Nat.casesOn n (f 0) g)
    rw [List.cons_append]
    iapply bigSepL_cons.2
    iframe H0 Hxy

private theorem cells_length (xs : List w8) :
    cells (GF := GF) xs ⊢ ⌜xs.length < 2 ^ 47⌝ := by
  unfold cells
  iintro ⟨%f, H⟩
  icases own_cells_addrs f xs (fun _ v => #v) $$ H with %H
  obtain ⟨Hnd, Hb⟩ := H
  ipureintro
  have hlt := nodup_length_lt_of_bounded _ (2 ^ 47) (by decide) Hnd (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := Hb i (List.mem_range.1 hi)
    unfold maxAddr at this
    omega)
  simpa only [List.length_map, List.length_range] using hlt

omit [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext] in
private theorem rangeReqSize_lt (c : RangeReqC)
    (h : c.key.length + c.rangeEnd.length + c.uf.length < 2 ^ 47) :
    rangeReqSize c < 2 ^ 48 := by
  have h1 := kvReqCodec_lenSize_le c.key (by omega)
  have h2 := kvReqCodec_lenSize_le c.rangeEnd (by omega)
  have h3 := kvReqCodec_varSize_le c.limit
  have h4 := kvReqCodec_varSize_le c.revision
  have h5 := kvReqCodec_varSize_le (W64 (sint.Z c.sortOrder))
  have h6 := kvReqCodec_varSize_le (W64 (sint.Z c.sortTarget))
  have h7 := kvReqCodec_varSize_le c.minModRevision
  have h8 := kvReqCodec_varSize_le c.maxModRevision
  have h9 := kvReqCodec_varSize_le c.minCreateRevision
  have h10 := kvReqCodec_varSize_le c.maxCreateRevision
  have b1 := rangeReqBoolSize_le c.serializable
  have b2 := rangeReqBoolSize_le c.keysOnly
  have b3 := rangeReqBoolSize_le c.countOnly
  unfold rangeReqSize
  omega

theorem rangeReqDecSt_size (l : Loc) (c : RangeReqC) (serializable : Bool) :
    rangeReqDecSt (GF := GF) l c ⊢
      ⌜rangeReqSize { c with serializable := serializable } < 2 ^ 48⌝ := by
  unfold rangeReqDecSt bytesNilOwn
  iintro ⟨%v, -, ⟨Hk, -⟩, ⟨He, -⟩, -, Hu, -⟩
  ihave Hk := cells_of_slice _ _ $$ Hk
  ihave He := cells_of_slice _ _ $$ He
  ihave Hu := cells_of_slice _ _ $$ Hu
  ihave Hke := cells_append _ _ $$ Hk He
  ihave H := cells_append _ _ $$ Hke Hu
  icases cells_length _ $$ H with %h
  ipureintro
  apply rangeReqSize_lt
  simpa only [List.length_append] using h

end Perennial.EtcdGrove.grpcproxy.cache
