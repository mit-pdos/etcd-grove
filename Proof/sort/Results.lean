/-
`sort`'s exported result (#90): `sort.Sort`'s one spec, `sort.«Sort».gapLessSpec`
(`Spec/sort/SortAnyLess.lean`), linked in `SortAnyLessLinked.lean` (`wp_gapLess`; `wp_anyLess` is
its `none` instance). The near-order proof: `notes/sort-gap-proof.md`. Its trust base is the
collection `etc/tcb-collections/sort-gap.txt`.

`#print axioms` on a result is its trust base.
-/
module

public import Proof.sort.SortAnyLessLinked

@[expose] public section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.sort.Assumptions]

/-- **`sort.Sort`, with or without the premise on `Less`**: a permutation, and under the premise
near-sorted within the clock's advance `T1 − T0`. -/
theorem sort.«Sort».result_gapLess : sort.«Sort».gapLessSpec (GF := GF) (hG := hG) :=
  sort.«Sort».wp_gapLess

end results

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.sort.«Sort».wp_gapLess
#print axioms Perennial.EtcdGrove.sort.«Sort».result_gapLess
