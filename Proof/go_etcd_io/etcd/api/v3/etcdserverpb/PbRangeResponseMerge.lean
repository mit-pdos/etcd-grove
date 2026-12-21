/-
**`etcdserverpb.RangeResponse`'s merge** (`proto.Merge` at `RangeResponse`, the client's streamed `Get`:
`GetStreamToGetResponse`, `client/v3/kv.go`, merges each chunk's `RangeResponse` into `&pb.RangeResponse{}`;
#101 item 7, 2026-12-21):

- **The merge** `pbRangeRespMerge` (`PbMergeOk.lean`'s `PbMergeC`): the destination `rangeRespDecSt` (owned,
  its slices with their capacity, its `Header` and elements writable: what `PbModelMergeFrom` merges into), the
  content merge `rangeRespMergeC`; `pbRangeRespC_mergeOk`, its `PbMergeOk` from the specs of `PbModelSelf`
  and `PbModelMerge` (closed in `PbRangeResponseCodecOkLinked.lean`).
- **The empty destination** (`rangeRespDecSt_empty`): the zero `RangeResponse` `&pb.RangeResponse{}`
  allocates is a destination at `rangeRespEmpty`.
- **Reading the result** (`rangeRespDecSt_read`): a destination whose unknown fields are valid (every
  content the decoder or a frozen message holds: `rangeRespRoC_valid`, kept by a merge,
  `rangeRespUfValid_merge`) splits, as the decoded reply does (`rangeRespDecC_split`), into its frozen rest
  (`rangeRespRest`: not nil, `Header` nil iff no header, else the frozen `ResponseHeader` at the header's
  content, `More`, `Count`) and its `Kvs` cells owned, each element a frozen `KeyValue` (`rangeRespKvsOwn`).
- **Merging a list of contents** (`rangeRespMergeFold_*`, over `List.foldl rangeRespMergeC c cs`): the key-values
  concatenated, `More` set iff some is, `Count` the last non-zero one (`lastNZ`), the header the present ones
  merged in order (`optHdrMergeC`), present iff some is, its `Revision` the last non-zero one of the present
  headers, the unknown fields concatenated, valid if all are.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbMergeOk
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelSelf
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.RangeResponse__PbModelMerge

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

/-! ### The contents: merging a list -/

/-- **The last non-zero of `xs`, else `d`** (a merged scalar: a set one overwrites). -/
def lastNZ (d : w64) (xs : List w64) : w64 := xs.foldl (fun a x => if x = 0 then a else x) d

@[simp] theorem lastNZ_nil (d : w64) : lastNZ d [] = d := rfl

theorem lastNZ_cons (d x : w64) (xs : List w64) :
    lastNZ d (x :: xs) = lastNZ (if x = 0 then d else x) xs := rfl

theorem lastNZ_append_singleton (d x : w64) (xs : List w64) :
    lastNZ d (xs ++ [x]) = if x = 0 then lastNZ d xs else x := by
  simp only [lastNZ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **A non-zero last one is the result.** -/
theorem lastNZ_last (d x : w64) (xs : List w64) (h : x ≠ 0) : lastNZ d (xs ++ [x]) = x := by
  rw [lastNZ_append_singleton]; simp only [h, ↓reduceIte]

/-- **All zero: the default.** -/
theorem lastNZ_zeros (d : w64) (xs : List w64) (h : ∀ x ∈ xs, x = 0) : lastNZ d xs = d := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    rw [lastNZ_cons]; simp only [h x (List.mem_cons_self ..), ↓reduceIte]
    exact ih d (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **A present header merged into an optional one** (`rangeRespMergeC`'s header: allocated empty if nil). -/
def optHdrMergeC (o s : Option HdrC) : Option HdrC :=
  match s with
  | none => o
  | some sh => some (hdrMergeC (o.getD hdrEmpty) sh)

theorem rangeRespMergeC_header (c s : RangeRespC) :
    (rangeRespMergeC c s).header = optHdrMergeC c.header s.header := rfl
theorem rangeRespMergeC_kvs (c s : RangeRespC) : (rangeRespMergeC c s).kvs = c.kvs ++ s.kvs := rfl
theorem rangeRespMergeC_more (c s : RangeRespC) : (rangeRespMergeC c s).more = (s.more || c.more) := rfl
theorem rangeRespMergeC_count (c s : RangeRespC) :
    (rangeRespMergeC c s).count = if s.count = 0 then c.count else s.count := rfl
theorem rangeRespMergeC_uf (c s : RangeRespC) : (rangeRespMergeC c s).uf = c.uf ++ s.uf := rfl

/-- **The key-values: concatenated.** -/
theorem rangeRespMergeFold_kvs (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).kvs = c.kvs ++ cs.flatMap (·.kvs) := by
  induction cs generalizing c with
  | nil => simp
  | cons s cs ih => rw [List.foldl_cons, ih, rangeRespMergeC_kvs, List.flatMap_cons, List.append_assoc]

/-- **`More`: set iff some is.** -/
theorem rangeRespMergeFold_more (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).more = (c.more || cs.any (·.more)) := by
  induction cs generalizing c with
  | nil => simp
  | cons s cs ih =>
    rw [List.foldl_cons, ih, rangeRespMergeC_more, List.any_cons]
    cases c.more <;> cases s.more <;> simp

/-- **`Count`: the last non-zero one.** -/
theorem rangeRespMergeFold_count (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).count = lastNZ c.count (cs.map (·.count)) := by
  induction cs generalizing c with
  | nil => rfl
  | cons s cs ih => rw [List.foldl_cons, ih, rangeRespMergeC_count, List.map_cons, lastNZ_cons]

/-- **The unknown fields: concatenated.** -/
theorem rangeRespMergeFold_uf (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).uf = c.uf ++ cs.flatMap (·.uf) := by
  induction cs generalizing c with
  | nil => simp
  | cons s cs ih => rw [List.foldl_cons, ih, rangeRespMergeC_uf, List.flatMap_cons, List.append_assoc]

/-- **The header: the present ones merged in order.** -/
theorem rangeRespMergeFold_header (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).header = (cs.map (·.header)).foldl optHdrMergeC c.header := by
  induction cs generalizing c with
  | nil => rfl
  | cons s cs ih => rw [List.foldl_cons, ih, rangeRespMergeC_header, List.map_cons, List.foldl_cons]

/-- **The header: present iff some is.** -/
theorem rangeRespMergeFold_header_isSome (c : RangeRespC) (cs : List RangeRespC) :
    (cs.foldl rangeRespMergeC c).header.isSome = (c.header.isSome || cs.any (·.header.isSome)) := by
  induction cs generalizing c with
  | nil => simp
  | cons s cs ih =>
    rw [List.foldl_cons, ih, rangeRespMergeC_header, List.any_cons]
    cases hs : s.header <;> cases hc : c.header <;> simp [optHdrMergeC]

/-- **The header's `Revision`: the last non-zero one of the present headers** (`0` if none). -/
theorem rangeRespMergeFold_revision (c : RangeRespC) (cs : List RangeRespC) :
    ((cs.foldl rangeRespMergeC c).header.getD hdrEmpty).revision =
      lastNZ (c.header.getD hdrEmpty).revision ((cs.filterMap (·.header)).map (·.revision)) := by
  induction cs generalizing c with
  | nil => rfl
  | cons s cs ih =>
    rw [List.foldl_cons, ih, rangeRespMergeC_header]
    cases hs : s.header with
    | none => simp [optHdrMergeC, hs]
    | some sh =>
      simp only [optHdrMergeC, List.filterMap_cons, hs, List.map_cons, lastNZ_cons, Option.getD_some]
      simp only [hdrMergeC]

/-- **Merging keeps the unknown fields valid.** -/
theorem rangeRespUfValid_merge (c s : RangeRespC) (hc : rangeRespUfValid c) (hs : rangeRespUfValid s) :
    rangeRespUfValid (rangeRespMergeC c s) := by
  obtain ⟨hc0, hc1, hc2⟩ := hc
  obtain ⟨hs0, hs1, hs2⟩ := hs
  refine ⟨ufWire_append hc0 hs0, ?_, ?_⟩
  · intro h hh
    rw [rangeRespMergeC_header] at hh
    cases hsh : s.header with
    | none => rw [hsh] at hh; exact hc1 h hh
    | some sh =>
      rw [hsh] at hh
      simp only [optHdrMergeC, Option.some.injEq] at hh
      subst hh
      have h0 : ufWire respHeaderSchema (c.header.getD hdrEmpty).uf := by
        cases hch : c.header with
        | none => exact ufWire_nil _
        | some ch => exact hc1 ch hch
      exact ufWire_append h0 (hs1 sh hsh)
  · intro k hk
    rw [rangeRespMergeC_kvs, List.mem_append] at hk
    rcases hk with hk | hk
    · exact hc2 k hk
    · exact hs2 k hk

theorem rangeRespUfValid_empty : rangeRespUfValid rangeRespEmpty := by
  refine ⟨ufWire_nil _, ?_, ?_⟩ <;> simp [rangeRespEmpty]

/-- **Merging a list keeps the unknown fields valid.** -/
theorem rangeRespUfValid_fold (c : RangeRespC) (cs : List RangeRespC) (hc : rangeRespUfValid c)
    (hcs : ∀ s ∈ cs, rangeRespUfValid s) : rangeRespUfValid (cs.foldl rangeRespMergeC c) := by
  induction cs generalizing c with
  | nil => exact hc
  | cons s cs ih =>
    rw [List.foldl_cons]
    exact ih _ (rangeRespUfValid_merge c s hc (hcs s (List.mem_cons_self ..)))
      (fun t ht => hcs t (List.mem_cons_of_mem _ ht))

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`RangeResponse`'s merge** (see the file header). -/
def pbRangeRespMerge : PbMergeC (pbRangeRespC (GF := GF)) where
  dst := rangeRespDecSt
  merge := rangeRespMergeC

@[simp] theorem pbRangeRespMerge_dst : (pbRangeRespMerge (GF := GF)).dst = rangeRespDecSt := rfl
@[simp] theorem pbRangeRespMerge_merge : (pbRangeRespMerge (GF := GF)).merge = rangeRespMergeC := rfl

open Iris.ProofMode in
/-- **The empty destination**: the zero `RangeResponse` (`&pb.RangeResponse{}`). -/
theorem rangeRespDecSt_empty (l : Loc) :
    l ↦ (zero_val etcdserverpb.RangeResponse) ⊢ rangeRespDecSt (GF := GF) l rangeRespEmpty := by
  iintro Hl
  unfold rangeRespDecSt
  iexists _
  iframe Hl
  simp only [rangeRespEmpty, optHdrDec]
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact ⟨rfl, rfl⟩
  isplitr
  · iexists []
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iapply BigSepL2.bigSepL2_nil.2; itrivial
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

open Iris.ProofMode in
/-- **Reading the result** (see the file header): its frozen rest and its owned `Kvs` cells. -/
theorem rangeRespDecSt_read (l : Loc) (c : RangeRespC) (hu : rangeRespUfValid c) (E : CoPset) :
    rangeRespDecSt (GF := GF) l c ⊢ |={E}=> rangeRespRest l c ∗ rangeRespKvsOwn l c := by
  iintro H
  imod (rangeRespDecSt_dec l c hu E) $$ H with H
  iapply (rangeRespDecC_split l c E)
  rw [pbRangeRespC_decC]
  iexact H

variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **`RangeResponse`'s generated merge methods meet `PbMergeOk`** at `pbRangeRespMerge`. -/
theorem pbRangeRespC_mergeOk
    (wp_Self : RangeResponse.PbModelSelf.spec (GF := GF) (hG := hG))
    (wp_Merge : RangeResponse.PbModelMerge.spec (GF := GF) (hG := hG)) :
    PbMergeOk (pbRangeRespC (GF := GF)) pbRangeRespMerge := by
  unfold PbMergeOk
  simp only [pbRangeRespC_ty, pbRangeRespC_roC, pbRangeRespMerge_dst, pbRangeRespMerge_merge]
  exact ⟨by go_type_set, wp_Self, wp_Merge⟩

end defs

end EtcdPb
end EtcdGrove
end Perennial
