/-
The sorter whose `Less` reads a clock (`sorterGap x R clk key`), for the near-order proof of
`sort.Sort` (#90, `notes/sort-gap-proof.md`): `Len` and `Swap` as `sorterAnySpec`'s, and `Less(i, j)`
on `a`, `b`, given the clock at `t` (`clk t`, exclusive: the cursor), reads it at `t ≤ u ≤ v`, gives
`clk v` back, and is right when `true` (`key a ≤ key b`), wrong by at most `v − u` when `false`
(`key b ≤ key a + (v − u)`). The text is the `some g` arm of `sorterGapSpec` in the drafted spec
(`notes/sort-gapless.md` on `lease-sortax/2026-12-08`, `g.clk`, `g.key`), so that it is that arm by
`rfl` when the spec lands.

The calls as the helpers' proofs use them (`wp_gap_Less` folds the read `u` into the cursor `t`:
`v − u ≤ v − t`), and `sorterGap_any`: the sorter is a `sorterAnySpec` one, the clock held at some
`t ≥ t0` inside the list predicate, so the order-free helpers' proofs apply unchanged.
-/
module

public import Proof.sort.AnyLessBasics
public import Proof.sort.NearOrder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace sortGap

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable {E : Type}

/-- **The sorter of a clock-reading `Less`.** -/
def sorterGap (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) : IProp GF :=
  iprop(
    □ (∀ l : List E,
      {{ R l }} (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
      {{ RET #(W64 l.length); R l }}) ∗
    □ (∀ (l : List E) (i j : w64) (a b : E) (t : Int),
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
      {{ R l ∗ clk t }} (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
      {{ (r : Bool), RET #r; R l ∗ ∃ u v : Int, clk v ∗
          ⌜t ≤ u ∧ u ≤ v ∧ (r = true → key a ≤ key b) ∧
            (r = false → key b ≤ key a + (v - u))⌝ }}) ∗
    □ (∀ (l : List E) (i j : w64) (a b : E),
      ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
      {{ R l }} (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
      {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }}))

instance sorterGap_persistent (x : GoInterfaceOk) (R : List E → IProp GF)
    (clk : Int → IProp GF) (key : E → Int) : Persistent (sorterGap x R clk key) := by
  unfold sorterGap; infer_instance

theorem wp_gap_Len (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) :
    {{ sorterGap x R clk key ∗ R l }}
      (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
    {{ RET #(W64 l.length); R l }} := by
  iintro %Φ ⟨#Hs, Hl⟩ HΦ
  unfold sorterGap
  icases Hs with ⟨#HLen, -, -⟩
  iapply HLen $$ Hl HΦ

/-- `Less(i, j)` from the cursor `t`: the clock ends at `v ≥ t`; a `false` answer is wrong by at
most `v − t`. -/
theorem wp_gap_Less (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (i j : w64) (a b : E) (t : Int) (hi : 0 ≤ sint.Z i)
    (hj : 0 ≤ sint.Z j) (ha : l[sint.nat i]? = some a) (hb : l[sint.nat j]? = some b) :
    {{ sorterGap x R clk key ∗ R l ∗ clk t }}
      (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
    {{ (r : Bool), RET #r; R l ∗ ∃ v : Int, clk v ∗
        ⌜t ≤ v ∧ (r = true → key a ≤ key b) ∧ (r = false → key b ≤ key a + (v - t))⌝ }} := by
  iintro %Φ ⟨#Hs, Hl, Hc⟩ HΦ
  unfold sorterGap
  icases Hs with ⟨-, #HLess, -⟩
  iapply HLess $$ %l %i %j %a %b %t [] [$Hl $Hc]
  · ipureintro; exact ⟨hi, hj, ha, hb⟩
  inext
  iintro %r ⟨Hl, %u, %v, Hc, %Hp⟩
  iapply HΦ
  iframe
  ipureintro
  obtain ⟨h1, h2, h3, h4⟩ := Hp
  refine ⟨by omega, h3, fun hr => ?_⟩
  have := h4 hr
  omega

theorem wp_gap_Swap (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (l : List E) (i j : w64) (a b : E) (hi : 0 ≤ sint.Z i) (hj : 0 ≤ sint.Z j)
    (ha : l[sint.nat i]? = some a) (hb : l[sint.nat j]? = some b) :
    {{ sorterGap x R clk key ∗ R l }}
      (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
    {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }} := by
  iintro %Φ ⟨#Hs, Hl⟩ HΦ
  unfold sorterGap
  icases Hs with ⟨-, -, #HSwap⟩
  iapply HSwap $$ %l %i %j %a %b [] Hl HΦ
  ipureintro; exact ⟨hi, hj, ha, hb⟩

/-- The list predicate with the clock in it, at some `t ≥ t0`. -/
def withClk (R : List E → IProp GF) (clk : Int → IProp GF) (t0 : Int) (l : List E) : IProp GF :=
  iprop(R l ∗ ∃ t : Int, clk t ∗ ⌜t0 ≤ t⌝)

/-- A clock-reading sorter is a `sorterAnySpec` one, the clock inside the list predicate. -/
theorem sorterGap_any (x : GoInterfaceOk) (R : List E → IProp GF) (clk : Int → IProp GF)
    (key : E → Int) (t0 : Int) :
    sorterGap x R clk key ⊢ sorterAnySpec x (withClk R clk t0) := by
  iintro #Hs
  unfold sorterAnySpec
  isplitr
  · iintro !> %l %Φ !> Hl HΦ
    unfold withClk
    icases Hl with ⟨Hl, Hc⟩
    iapply wp_gap_Len x R clk key l $$ [$Hs $Hl]
    inext
    iintro Hl
    iapply HΦ
    iframe
  isplitr
  · iintro !> %l %i %j %a %b %Hb %Φ !> Hl HΦ
    unfold withClk
    icases Hl with ⟨Hl, %t, Hc, %Ht⟩
    obtain ⟨h1, h2, h3, h4⟩ := Hb
    iapply wp_gap_Less x R clk key l i j a b t h1 h2 h3 h4 $$ [$Hs $Hl $Hc]
    inext
    iintro %r ⟨Hl, %v, Hc, %Hv⟩
    iapply HΦ
    iframe
    ipureintro
    omega
  · iintro !> %l %i %j %a %b %Hb %Φ !> Hl HΦ
    unfold withClk
    icases Hl with ⟨Hl, Hc⟩
    obtain ⟨h1, h2, h3, h4⟩ := Hb
    iapply wp_gap_Swap x R clk key l i j a b h1 h2 h3 h4 $$ [$Hs $Hl]
    inext
    iintro Hl
    iapply HΦ
    iframe

end defs

end sortGap

end EtcdGrove
end Perennial
