/-
**What the generated marshal writes, at every size** (`PbExactOk`; K-a2's repair, 2026-12-28, after the review
`notes/axiom-review/grpc-codecok-switch.md`).

`PbCodecOk`, `PbOwnedOk` and `PbMarshalFailOk` say what `PbModelAppend` writes only at a content whose declared
`size` is below `2 ^ 48`, and what `PbModelSize` returns only below `2 ^ 63`. An instance may therefore declare a size
of `2 ^ 63` for a copy of a content and choose the copy's encoding freely (`SizeLie.lean`). This contract has no size
premise: `PbModelSize`, then a cached `PbModelAppend`, on a message held at **any** content `c`, and if `nil` comes back
the bytes are `pbEncC I c`, whatever `c`'s declared size. It is true of the generated code at every size: a slice has
fewer than `2 ^ 63` bytes, and the length prefix written before a sub-message is compared with the bytes that follow
it (a stale or wrapped size is an error, `size mismatch`).

- `PbModelSize` gives the message back as it was held. Without this the second clause could be met by an owned
  predicate that fixes a stale size cache, at which every append of a sub-message is an error; the marshal real code
  runs is after `PbModelSize(false)` (a cached `PbModelSize(true)` in between only reads).
- `Q c` is what else a `nil` says of the content: that it marshals (`PbMarshalFailOk`'s converse, here at every size),
  or nothing (`fun _ => True`), for a type whose `marshals` holds more than `Marshal` checks (`TxnRequest`,
  `TxnResponse`: the nesting depth, which only `Unmarshal` checks).
-/
module

public import Proof.google_golang_org.protobuf.proto.PbHeld

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The generated marshal's bytes, at every size** (see the file header). -/
def PbExactOk (I : PbTypeC GF) (O : PbOwned I) (Q : I.data.C → Prop) : Prop :=
  -- `PbModelSize(false)` gives the message back
  (∀ (h : PbHold) (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ pbHeld I O h l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; pbHeld I O h l c }}) ∧
  -- `PbModelAppend(b, true)`, whatever the size caches hold: if `nil`, `c`'s encoding was appended
  (∀ (h : PbHold) (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ pbHeld I O h l c ∗ b ↦* bs ∗
        ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
        (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        pbHeld I O h l c ∗
        (⌜err = GoInterface.nil⌝ -∗
          b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜Q c⌝) }})

/-- `PbExactOk` from its clauses for a frozen and for an owned message. -/
theorem pbExactOk_intro {I : PbTypeC GF} {O : PbOwned I} {Q : I.data.C → Prop}
    (h1 : ∀ (l : Loc) (c : I.data.C),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c }}
        (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; True }})
    (h2 : ∀ (l : Loc) (c : I.data.C),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownC l c }}
        (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; O.ownC l c }})
    (h3 : ∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ b ↦* bs ∗
          ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
          (Val #true))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
          ⌜err = GoInterface.nil⌝ -∗
            b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜Q c⌝ }})
    (h4 : ∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ O.ownC l c ∗ b ↦* bs ∗
          ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b))
          (Val #true))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
          O.ownC l c ∗
          (⌜err = GoInterface.nil⌝ -∗
            b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜Q c⌝) }}) :
    PbExactOk I O Q := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _) l c
    · exact h2 l c
    · simp only [pbHeld]
      iintro %Φ ⟨Hi, #Hro⟩ HΦ
      iapply (h1 l c) $$ [$Hi $Hro]
      inext
      iintro %n -
      iapply HΦ
      iexact Hro
  · rintro (_ | _) l c b bs
    · exact h4 l c b bs
    · simp only [pbHeld]
      iintro %Φ ⟨Hi, #Hro, Hb, Hcap⟩ HΦ
      iapply (h3 l c b bs) $$ [$Hi $Hro $Hb $Hcap]
      inext
      iintro %b' %err Hr
      iapply HΦ
      iframe Hr
      iexact Hro

/-- A weaker `Q`. -/
theorem PbExactOk.mono {I : PbTypeC GF} {O : PbOwned I} {Q Q' : I.data.C → Prop} (h : PbExactOk I O Q)
    (hq : ∀ c, Q c → Q' c) : PbExactOk I O Q' := by
  refine ⟨h.1, fun hd l c b bs => ?_⟩
  iintro %Φ Hpre HΦ
  iapply (h.2 hd l c b bs) $$ Hpre
  inext
  iintro %b' %err ⟨Hh, Hr⟩
  iapply HΦ
  iframe Hh
  iintro %He
  ihave ⟨Hb, Hc, %Hq⟩ := Hr $$ %He
  iframe
  ipureintro; exact hq c Hq

end defs

end EtcdGrove
end Perennial
