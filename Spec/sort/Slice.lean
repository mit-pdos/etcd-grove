/-
`sort.Slice(x, less)` (names-only in Perennial: it swaps the slice's elements through reflection,
`reflectlite.Swapper(x)`), on a slice `s` of `E`s (element type `Et`) holding `xs`, and a
`less(i, j)` that, on indices of the slice while it holds some permutation `ys` of `xs`, returns
`lt ys[i] ys[j]` and keeps the slice and a resource `P`: for a strict weak order `lt` and at most
`2^62` elements (as `sort.Sort`), it leaves the slice holding a permutation of `xs` in which no
element is `lt` an earlier one. The trust boundary: an axiom, `Proof/sort/Slice.lean`. True of Go
(`sort/slice.go`, `zsortfunc.go`):

    func Slice(x any, less func(i, j int) bool) {
        rv := reflectlite.ValueOf(x)
        swap := reflectlite.Swapper(x)
        length := rv.Len()
        limit := bits.Len(uint(length))
        pdqsort_func(lessSwap{less, swap}, 0, length, limit)
    }

`x` is a slice (`Swapper` and `Len` panic on any other kind), so `length` is its length and `swap`
exchanges two of its elements in place (a no-op for fewer than two); `pdqsort_func` is
`zsortinterface.go`'s `pdqsort` (which Perennial proves, `sort.wp_Sort`: `Spec/sort/Sort.lean`)
with `data.Less`/`data.Swap` replaced by `less`/`swap`: it calls `less` and `swap` only on indices
in `[0, length)`, so between calls the slice holds a permutation of `xs`, and for a `less` that
agrees with a strict weak order it leaves the slice sorted by it (the sort is not stable). `less`
is called in the curried form Goose gives a call of a function value (`App (App f i) j`).
Needed by etcd-io/etcd#22304's `cohortsByRevision` (the watchers sorted by `minRev`). Lean-first.
-/
module

public import Perennial.Proof.sort
public import Perennial.Proof.slices.SortBasics

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev sort.Slice.spec : Prop :=
  ∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (s : GoSlice) (xs : List E) (less : GoFunc) (P : IProp GF)
    (lt : E → E → Bool),
  slices.StrictWeakOrder (fun a b => lt a b = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ s ↦* xs ∗ P ∗ ⌜xs.length ≤ 2 ^ 62⌝ ∗
      □ (∀ (ys : List E) (i j : w64) (a b : E) (Φ : val → IProp GF),
        ⌜xs.Perm ys ∧ 0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ ys[sint.nat i]? = some a ∧
          ys[sint.nat j]? = some b⌝ -∗
        s ↦* ys -∗ P -∗ (s ↦* ys -∗ P -∗ Φ #(lt a b)) -∗
        WP (App (App (Val #less) (Val #i)) (Val #j)) {{ Φ }}) }}
    (App (App (Val #(functions _root_.Perennial.sort.Slice' []))
      (Val #(interface.mkOk (go.GoType.SliceType Et) #s))) (Val #less))
  {{ (xs' : List E), RET #(); s ↦* xs' ∗ P ∗
      ⌜xs.Perm xs' ∧ ∀ (i j : Nat) (a b : E), xs'[i]? = some a → xs'[j]? = some b → i < j →
        lt b a = false⌝ }}

end spec

end EtcdGrove
end Perennial
