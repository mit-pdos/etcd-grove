/-
**Attack F, rebuilt against the new contract** (review of `zp3-ax-reg/2026-12-28` @ `d8b79778c95`;
`notes/axiom-review/grpc-codecok-switch.md`, attack F): an instance with `marshals` strengthened by a predicate `P`
that Go does not check (`Value ≠ "secret"`).
- `strict_codecOk`: it still meets `PbCodecOk`, as the first review said (`PbOwnedOk` is alike).
- `strict_fail_refuses`: were `PbMarshalFailOk` to hold of it, the generated append of a fresh frozen message at a
  content without `P` would return a non-nil error. Go's returns `nil` (`PbCodecOk`'s append clause, at the honest
  instance): this is the clause that stops the attack.
- `strict_marshals_send`: through `SendMarshalsW`, a sender holds only contents with `P`: what the receiver learns is true.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.google_golang_org.grpc.InvGrpcCodec

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace axiomcx.grpccodecok

open Iris Iris.BI Iris.ProofMode

section strict
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `I` with `marshals` strengthened by `P`. -/
def strictI (I : PbTypeC GF) (P : I.data.M → Prop) : PbTypeC GF where
  data := { I.data with marshals := fun m => I.data.marshals m ∧ P m }
  encd := { enc := I.encd.enc, enc_ok := fun c hm hu hs => I.encd.enc_ok c hm.1 hu hs }

def strictO (I : PbTypeC GF) (O : PbOwned I) (P : I.data.M → Prop) : PbOwned (strictI I P) where
  ownC := O.ownC
  ownCFresh := O.ownCFresh
  anyC := O.anyC

theorem strict_ty (I : PbTypeC GF) (P : I.data.M → Prop) : (strictI I P).data.ty = I.data.ty := rfl
theorem strict_roC (I : PbTypeC GF) (P : I.data.M → Prop) : (strictI I P).data.roC = I.data.roC := rfl
theorem strict_blank (I : PbTypeC GF) (P : I.data.M → Prop) : (strictI I P).data.blank = I.data.blank := rfl
theorem strict_decC (I : PbTypeC GF) (P : I.data.M → Prop) (l : Loc) (c : I.data.C) :
    I.data.decC l c ⊢ (strictI I P).data.decC l c := .rfl

theorem strict_codecOk {I : PbTypeC GF} {P : I.data.M → Prop} (h : PbCodecOk I) : PbCodecOk (strictI I P) := by
  obtain ⟨t1, t2, fresh, ⟨f1, f2, f3⟩, h1, h2, h3, h4, h5⟩ := h
  refine ⟨t1, t2, fresh, ⟨f1, f2, fun l c b bs hm hs => f3 l c b bs hm.1 hs⟩, h1, ?_, h3, ?_, ?_⟩
  · intro l c
    have h' := h2 l c
    simp only [strict_ty, strict_roC, strict_blank]
    iintro %Φ Hpre HΦ
    iapply h' $$ Hpre
    inext
    iintro %r %hr
    iapply HΦ
    ipureintro; exact fun hm => hr hm.1
  · intro b bs dq l
    have h' := h4 b bs dq l
    simp only [strict_ty, strict_roC, strict_blank]
    iintro %Φ Hpre HΦ
    iapply h' $$ Hpre
    inext
    iintro %err ⟨Hb, %hn, Hd⟩
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro; rintro ⟨c₀, hm, hu, he⟩; exact hn ⟨c₀, hm.1, hu, he⟩
    iintro %he
    ihave ⟨%c, Hd, %hq⟩ := Hd $$ %he
    iexists c
    isplitl [Hd]
    · iapply (strict_decC I P) $$ Hd
    ipureintro
    exact ⟨hq.1, hq.2.1, hq.2.2.1, fun c₀ hm hu he => hq.2.2.2 c₀ hm.1 hu he⟩
  · intro l c
    have h' := h5 l c
    simp only [strict_ty, strict_roC, strict_blank]
    iintro %Φ Hpre HΦ
    iapply h' $$ Hpre
    inext
    iintro %l' ⟨%c', Hd, %hq⟩
    iapply HΦ
    iexists c'
    isplitl [Hd]
    · iapply (strict_decC I P) $$ Hd
    ipureintro
    exact ⟨hq.1, hq.2.1, fun hm => hq.2.2 hm.1⟩

/-- **`PbMarshalFailOk` of the strict instance claims that Go refuses a message Go marshals.** -/
theorem strict_fail_refuses {I : PbTypeC GF} {O : PbOwned I} {P : I.data.M → Prop}
    (h : PbMarshalFailOk (strictI I P) (strictO I O P)) :
    ∃ fresh : Loc → I.data.C → IProp GF,
      ∀ (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8), ¬ P (I.data.modelOf c) →
      bs.length + I.data.size c < 2 ^ 48 →
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ I.data.roC l c ∗ fresh l c ∗ b ↦* bs ∗
          ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err); ⌜err ≠ GoInterface.nil⌝ }} := by
  obtain ⟨ok, fresh, h1, -, -, -, h5, -⟩ := h
  refine ⟨fresh, ?_⟩
  intro l c b bs hP hs
  have h5' := h5 l c b bs hs
  simp only [strict_ty, strict_roC] at h5'
  iintro %Φ Hpre HΦ
  iapply h5' $$ Hpre
  inext
  iintro %b' %err ⟨-, -, %hn⟩
  iapply HΦ
  ipureintro
  exact fun he => hP (h1 c (hn he)).2

/-- **Through `SendMarshalsW`, a sender's message has `P`.** -/
theorem strict_marshals_send {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {P : I.data.M → Prop} {toW : I.data.C → W}
    (h : T.SendMarshalsW wire enc (strictI I P) (strictO I O P) toW) (l : Loc) (m : T.M) :
    T.send l m ⊢ ⌜∃ c : I.data.C, toW c = wire m ∧ P (I.data.modelOf c)⌝ := by
  iintro H
  ihave ⟨%hd, %c, %Hp, -, -⟩ := (h l m) $$ H
  ipureintro
  exact ⟨c, Hp.1, Hp.2.1.2⟩

end strict

#print axioms strict_codecOk
#print axioms strict_fail_refuses
#print axioms strict_marshals_send

end axiomcx.grpccodecok
end EtcdGrove
end Perennial
