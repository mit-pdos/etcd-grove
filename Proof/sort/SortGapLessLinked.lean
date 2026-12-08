/-
`sort.Sort` with an optional premise on `Less`, linked (`sort.«Sort».wp_gapLess`,
`Spec/sort/SortGapLess.lean`): the near-order proofs of its helpers (`Proof/sort/*Gap.lean`,
`*Range.lean`; their specs `Proof/sort/GapSpecs.lean`) composed with the any-`Less` ones
(`SortAnyLessLinked.lean`) for `choosePivot` and the `none` case (#90, `notes/sort-gap-proof.md`).
-/
module

public import Proof.sort.SortAnyLessLinked
public import Proof.sort.SortGapLess
public import Proof.sort.pdqsortGap
public import Proof.sort.insertionSortGap
public import Proof.sort.siftDownGap
public import Proof.sort.heapSortGap
public import Proof.sort.partitionGap
public import Proof.sort.partitionEqualGap
public import Proof.sort.partialInsertionSortGap
public import Proof.sort.reverseRangeRange
public import Proof.sort.breakPatternsRange

@[expose] public section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

theorem sort.insertionSort.wp_gap : sort.insertionSort.gapSpec (GF := GF) (hG := hG) :=
  sort.insertionSort.wp_proofGap
theorem sort.siftDown.wp_gap : sort.siftDown.gapSpec (GF := GF) (hG := hG) :=
  sort.siftDown.wp_proofGap
theorem sort.heapSort.wp_gap : sort.heapSort.gapSpec (GF := GF) (hG := hG) :=
  sort.heapSort.wp_proofGap sort.siftDown.wp_gap
theorem sort.partition.wp_gap : sort.partition.gapSpec (GF := GF) (hG := hG) :=
  sort.partition.wp_proofGap
theorem sort.partitionEqual.wp_gap : sort.partitionEqual.gapSpec (GF := GF) (hG := hG) :=
  sort.partitionEqual.wp_proofGap
theorem sort.partialInsertionSort.wp_gap :
    sort.partialInsertionSort.gapSpec (GF := GF) (hG := hG) :=
  sort.partialInsertionSort.wp_proofGap
theorem sort.reverseRange.wp_range : sort.reverseRange.rangeSpec (GF := GF) (hG := hG) :=
  sort.reverseRange.wp_proofRange
theorem sort.breakPatterns.wp_range : sort.breakPatterns.rangeSpec (GF := GF) (hG := hG) :=
  sort.breakPatterns.wp_proofRange _root_.Perennial.sort.wp_nextPowerOfTwo
    _root_.Perennial.sort.xorshift.wp_Next
theorem sort.pdqsort.wp_gap : sort.pdqsort.gapSpec (GF := GF) (hG := hG) :=
  sort.pdqsort.wp_proofGap sort.insertionSort.wp_gap sort.heapSort.wp_gap
    sort.breakPatterns.wp_range sort.choosePivot.wp_anyLess sort.reverseRange.wp_range
    sort.partialInsertionSort.wp_gap sort.partitionEqual.wp_gap sort.partition.wp_gap
/-- **`sort.Sort`, with or without the premise on `Less`** (#90). -/
theorem sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec (GF := GF) (hG := hG) :=
  sort.«Sort».wp_proofGapLess sort.«Sort».wp_anyLess sort.pdqsort.wp_gap
    _root_.Perennial.math.bits.wp_Len

end link

end EtcdGrove
end Perennial
