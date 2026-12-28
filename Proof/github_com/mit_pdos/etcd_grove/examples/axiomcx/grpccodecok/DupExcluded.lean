/-
**A second kept negative test of `ProtoMsg.CodecOk` and `StreamMsg.CodecOk`: honest contents sharing an encoding**
(2026-12-28; asked with the review of `042d3f3bdc8`). `CodecAtW`'s receive clause has the premise that the decoded
content is the only one with its encoding. The instance `dupI` has two copies of each content, told apart by a `Bool`
that no predicate reads, both with the true `size` and the true encoding. It meets `PbExactOk` (`dup_exactOk`), and the
model `dupMsg`, whose received message is `False`, meets `CodecAtW` at it (`dup_codecAtW`, `s_dup_codecAtW`: the premise
is never met). So neither `PbExactOk` nor `CodecAtW` excludes it.

What does is the decode's contract in `PbCodecOk` and `PbOwnedOk`: the decoded content **is** every marshaling content with
those bytes, with no premise on sizes. `dupMsg_never_decodes` (and the stream's): were `dupMsg` `CodecOk`, at any instance,
Go's decode of a message a sender encoded would never return; `dupI_never_decodes` says the same of `PbCodecOk` at `dupI`
alone. Both are refuted by running a call. If that contract is weakened (its uniqueness dropped or given a size premise),
this file does not compile.
-/
module

public import Proof.google_golang_org.grpc.CodecOkBytes

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace axiomcx.grpccodecok

open Iris Iris.BI Iris.ProofMode

section dup
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `I`'s data with two copies of each content. -/
abbrev dupD (I : PbTypeC GF) : PbModelC GF where
  ty := I.data.ty
  M := I.data.M
  ro l m := iprop(∃ c : I.data.C × Bool, I.data.roC l c.1 ∗ ⌜I.data.modelOf c.1 = m⌝)
  ro_persistent _ _ := inferInstance
  marshals := I.data.marshals
  wire := I.data.wire
  eqv := I.data.eqv
  blank := I.data.blank
  dec := I.data.dec
  C := I.data.C × Bool
  roC l c := I.data.roC l c.1
  roC_persistent _ _ := inferInstance
  modelOf c := I.data.modelOf c.1
  levels c := I.data.levels c.1
  size c := I.data.size c.1
  tree := I.data.tree
  decOk c := I.data.decOk c.1
  ro_iff _ _ := .rfl
  roC_ufValid l c := I.data.roC_ufValid l c.1
  decC l c := I.data.decC l c.1
  decC_dec l c h := I.data.decC_dec l c.1 h

/-- The instance: both copies have the content's own encoding. -/
abbrev dupI (I : PbTypeC GF) : PbTypeC GF where
  data := dupD I
  encd := { enc := fun c => I.encd.enc c.1, enc_ok := fun c hm hu hs => I.encd.enc_ok c.1 hm hu hs }

abbrev dupO (I : PbTypeC GF) (O : PbOwned I) : PbOwned (dupI I) where
  ownC l c := O.ownC l c.1
  ownCFresh l c := O.ownCFresh l c.1
  anyC := O.anyC

theorem dup_held (I : PbTypeC GF) (O : PbOwned I) (hd : PbHold) (l : Loc) (c : I.data.C × Bool) :
    pbHeld (dupI I) (dupO I O) hd l c = pbHeld I O hd l c.1 := by
  cases hd <;> rfl

/-- **The duplicated instance meets `PbExactOk`**: its sizes and encodings are Go's. -/
theorem dup_exactOk {I : PbTypeC GF} {O : PbOwned I} {Q : I.data.C → Prop} (h : PbExactOk I O Q) :
    PbExactOk (dupI I) (dupO I O) (fun c => Q c.1) := by
  refine ⟨fun hd l c => ?_, fun hd l c b bs => ?_⟩
  · cases hd
    · exact h.1 .own l c.1
    · exact h.1 .frozen l c.1
  · cases hd
    · exact h.2 .own l c.1 b bs
    · exact h.2 .frozen l c.1 b bs

/-- **The message model**: `T`, but for its received message, `False`. -/
abbrev dupMsg (T : ProtoMsgT GF) : ProtoMsgT GF :=
  { T with
    recv := fun _ _ => iprop(False)
    recv_persistent := fun _ _ => inferInstance }

/-- **`CodecAtW` holds of it** at the duplicated instance: the receive clause's premise is never met. -/
theorem dup_codecAtW {T : ProtoMsgT GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (h : T.toProtoMsg.CodecAtW wire enc I O toW) :
    (dupMsg T).toProtoMsg.CodecAtW wire enc (dupI I) (dupO I O) (fun c => toW c.1) := by
  obtain ⟨hty, hsnd, hsend, hbl, hown, -, hwo⟩ := h
  refine ⟨hty, ?_, ?_, hbl, hown, ?_, ?_⟩
  · intro w bs hw
    obtain ⟨c, h1, h2, h3, h4⟩ := hsnd w bs hw
    exact ⟨(c, true), h1, h2, h3, h4⟩
  · intro l m
    show T.send l m ⊢ _
    iintro H
    ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hsend l m) $$ H
    iexists hd, ((c, true) : I.data.C × Bool)
    rw [dup_held]
    isplitr
    · ipureintro; exact Hp
    isplitl [Hh]
    · iexact Hh
    · iexact Hw
  · rintro l c hu huq he m hm
    exfalso
    obtain ⟨c1, -, hm1, hu1, he1⟩ := hsnd _ _ he
    have e1 := huq (c1, true) hm1 hu1 he1.symm
    have e2 := huq (c1, false) hm1 hu1 he1.symm
    have e := congrArg (fun x : I.data.C × Bool => x.2) (e1.trans e2.symm)
    exact absurd e (by simp)
  · intro m m' hw
    obtain ⟨h1, h2, h3, -, h5⟩ := hwo m m' hw
    exact ⟨h1, h2, h3, fun _ => .rfl, h5⟩

/-- **Were the model `CodecOk`** (at any instance), **Go's decode of a message a sender encoded would never return.** -/
theorem dupMsg_never_decodes {T : ProtoMsgT GF} (h : (dupMsg T).toProtoMsg.CodecOk) {e : T.M → List w8 → Prop}
    (he : T.enc = some e) (l : Loc) (m : T.M) (b : GoSlice) (bs : List w8) (dq : DFrac) (hm : e m bs) :
    {{ T.own l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ RET #(GoInterface.nil); |={⊤}=> False }} := by
  iintro %Φ Hpre HΦ
  iapply (ProtoMsg.CodecOk.unmarshal_recv (T := (dupMsg T).toProtoMsg) h he l m b bs dq hm) $$ Hpre
  inext
  iintro ⟨-, Hr⟩
  iapply HΦ
  imod Hr with ⟨Hf, -⟩
  imodintro
  iexact Hf

/-- **`PbCodecOk` alone excludes the duplicated instance**: it would make the decode of any content's encoding never
return. -/
theorem dupI_never_decodes {I : PbTypeC GF} (h : PbCodecOk (dupI I)) (c : I.data.C)
    (hm : I.data.marshals (I.data.modelOf c)) (hu : I.data.ufValid c) (l : Loc) (b : GoSlice) (dq : DFrac) :
    {{ I.data.blank l ∗ b ↦*{dq} (pbEncC I c) }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ (err : GoInterface), RET #err; False }} := by
  obtain ⟨-, -, fresh, -, -, -, -, h4, -⟩ := h
  iintro %Φ Hpre HΦ
  iapply (h4 b (pbEncC I c) dq l) $$ Hpre
  inext
  iintro %err ⟨-, %hn, Hd⟩
  ihave ⟨%c', -, %hq⟩ := Hd $$ %(hn ⟨(c, true), hm, hu, rfl⟩)
  exfalso
  have e1 := hq.2.2.2 (c, true) hm hu rfl
  have e2 := hq.2.2.2 (c, false) hm hu rfl
  have e := congrArg (fun x : I.data.C × Bool => x.2) (e1.symm.trans e2)
  exact absurd e (by simp)

/-! ## The same for a stream's messages -/

/-- **The message model**: `T`, but for its received message, `False`. -/
abbrev s_dupMsg (T : StreamMsgT GF) : StreamMsgT GF :=
  { T with recv := fun _ _ => iprop(False) }

/-- **`CodecAtW` holds of it** at the duplicated instance: the receive clause's premise is never met. -/
theorem s_dup_codecAtW {T : StreamMsgT GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (h : T.toStreamMsg.CodecAtW wire enc I O toW) :
    (s_dupMsg T).toStreamMsg.CodecAtW wire enc (dupI I) (dupO I O) (fun c => toW c.1) := by
  obtain ⟨hty, hsnd, hsend, hown, -, hwo⟩ := h
  refine ⟨hty, ?_, ?_, hown, ?_, ?_⟩
  · intro w bs hw
    obtain ⟨c, h1, h2, h3, h4⟩ := hsnd w bs hw
    exact ⟨(c, true), h1, h2, h3, h4⟩
  · intro l m
    show T.send l m ⊢ _
    iintro H
    ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hsend l m) $$ H
    iexists hd, ((c, true) : I.data.C × Bool)
    rw [dup_held]
    isplitr
    · ipureintro; exact Hp
    isplitl [Hh]
    · iexact Hh
    · iexact Hw
  · rintro l c hu huq he m hm
    exfalso
    obtain ⟨c1, -, hm1, hu1, he1⟩ := hsnd _ _ he
    have e1 := huq (c1, true) hm1 hu1 he1.symm
    have e2 := huq (c1, false) hm1 hu1 he1.symm
    have e := congrArg (fun x : I.data.C × Bool => x.2) (e1.trans e2.symm)
    exact absurd e (by simp)
  · intro m m' hw
    obtain ⟨h1, h2, h3, -⟩ := hwo m m' hw
    exact ⟨h1, h2, h3, fun _ => .rfl⟩

/-- **Were the model `CodecOk`** (at any instance), **Go's decode of a message a sender encoded would never return.** -/
theorem s_dupMsg_never_decodes {T : StreamMsgT GF} (h : (s_dupMsg T).toStreamMsg.CodecOk) {e : T.M → List w8 → Prop}
    (he : T.enc = some e) (l : Loc) (m : T.M) (b : GoSlice) (bs : List w8) (dq : DFrac) (hm : e m bs) :
    {{ T.own l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ RET #(GoInterface.nil); |={⊤}=> False }} := by
  iintro %Φ Hpre HΦ
  iapply (StreamMsg.CodecOk.unmarshal_recv (T := (s_dupMsg T).toStreamMsg) h he l m b bs dq hm) $$ Hpre
  inext
  iintro ⟨-, Hr⟩
  iapply HΦ
  iexact Hr

end dup

#print axioms dup_exactOk
#print axioms dup_codecAtW
#print axioms dupMsg_never_decodes
#print axioms dupI_never_decodes
#print axioms s_dup_codecAtW
#print axioms s_dupMsg_never_decodes

end axiomcx.grpccodecok
end EtcdGrove
end Perennial
