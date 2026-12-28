/-
**A counterexample to `ProtoMsg.CodecOk`** (review of `zp3-ax-reg/2026-12-28` @ `d8b79778c95`;
`notes/axiom-review/grpc-codecok-switch.md`, attack G): every clause of `PbCodecOk`, `PbOwnedOk` and
`PbMarshalFailOk` that says what `PbModelAppend` writes is stated for a content of size below `2 ^ 48`, by the
instance's **own** `size`, and `PbModelSize`'s clause says nothing at a `size` of `2 ^ 63` or more. So an instance may
have, beside each honest content `c`, a copy of it (the same object: `roC`, `ownC`, `decC`) whose `size` is `2 ^ 63`,
of which nothing is asked, its encoding any list. A sender with no bound (`wireLen` its default) holds its message at
the copy: the message's real bytes are then related to nothing, and the receiver's `recv` may be `False`.
`lieMsg_codecOk`: this, from any honest model.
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

section lie
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The copies' encoding: a list no Go slice holds. -/
def huge : List w8 := List.replicate (2 ^ 63) 0

theorem huge_length : huge.length = 2 ^ 63 := List.length_replicate

/-- The instance's data with two copies (`some _`) of each content (`none`), of size `2 ^ 63`. -/
def lieD (I : PbTypeC GF) : PbModelC GF where
  ty := I.data.ty
  M := I.data.M
  ro l m := iprop(∃ c : I.data.C × Option Bool, I.data.roC l c.1 ∗ ⌜I.data.modelOf c.1 = m⌝)
  ro_persistent _ _ := inferInstance
  marshals := I.data.marshals
  wire := I.data.wire
  eqv := I.data.eqv
  blank := I.data.blank
  dec := I.data.dec
  C := I.data.C × Option Bool
  roC l c := I.data.roC l c.1
  roC_persistent _ _ := inferInstance
  modelOf c := I.data.modelOf c.1
  levels c := I.data.levels c.1
  size c := match c.2 with | none => I.data.size c.1 | some _ => 2 ^ 63
  tree := I.data.tree
  decOk c := I.data.decOk c.1
  ro_iff _ _ := .rfl
  roC_ufValid l c := I.data.roC_ufValid l c.1
  decC l c := I.data.decC l c.1
  decC_dec l c h := I.data.decC_dec l c.1 h

/-- The instance: the copies' encoding is `huge`. -/
def lieI (I : PbTypeC GF) : PbTypeC GF where
  data := lieD I
  encd :=
    { enc := fun c => match c.2 with | none => I.encd.enc c.1 | some _ => huge
      enc_ok := by
        rintro ⟨c, _ | b⟩ hm hu hs
        · exact I.encd.enc_ok c hm hu hs
        · exact absurd hs (Nat.lt_irrefl _) }

def lieO (I : PbTypeC GF) (O : PbOwned I) : PbOwned (lieI I) where
  ownC l c := O.ownC l c.1
  ownCFresh l c := O.ownCFresh l c.1
  anyC := O.anyC

theorem lie_ty (I : PbTypeC GF) : (lieI I).data.ty = I.data.ty := rfl
theorem lie_blank (I : PbTypeC GF) : (lieI I).data.blank = I.data.blank := rfl
theorem lie_roC (I : PbTypeC GF) (l : Loc) (c : I.data.C × Option Bool) :
    (lieI I).data.roC l c = I.data.roC l c.1 := rfl
theorem lie_decC (I : PbTypeC GF) (l : Loc) (c : I.data.C × Option Bool) :
    (lieI I).data.decC l c = I.data.decC l c.1 := rfl
theorem lie_anyC (I : PbTypeC GF) (O : PbOwned I) : (lieO I O).anyC = O.anyC := rfl

theorem lie_decC' (I : PbTypeC GF) (l : Loc) (c : I.data.C) (f : Option Bool) :
    I.data.decC l c ⊢ (lieI I).data.decC l ((c, f) : I.data.C × Option Bool) := .rfl
theorem lie_roC' (I : PbTypeC GF) (l : Loc) (c : I.data.C) (f : Option Bool) :
    (lieI I).data.roC l ((c, f) : I.data.C × Option Bool) ⊢ I.data.roC l c := .rfl

/-- What a decode of a slice's bytes says of honest contents, it says of all: no slice holds `huge`. -/
theorem lie_enc {I : PbTypeC GF} {bs : List w8} (hl : bs.length < 2 ^ 63) {c₀ : I.data.C × Option Bool}
    (h : bs = pbEncC (lieI I) c₀) : c₀.2 = none ∧ bs = pbEncC I c₀.1 := by
  rcases c₀ with ⟨c, _ | b⟩
  · exact ⟨rfl, h⟩
  · exfalso
    have : bs = huge := h
    rw [this, huge_length] at hl
    exact Nat.lt_irrefl _ hl

theorem not_small (n : Nat) : ¬ (n + 2 ^ 63 < 2 ^ 48) := by omega

/-- **The lying instance meets `PbCodecOk`.** -/
theorem lie_codecOk {I : PbTypeC GF} (h : PbCodecOk I) : PbCodecOk (lieI I) := by
  obtain ⟨t1, t2, fresh, ⟨f1, f2, f3⟩, h1, h2, h3, h4, h5⟩ := h
  refine ⟨t1, t2, fun l c => fresh l c.1, ⟨fun l c => f1 l c.1, ?_, ?_⟩, ?_, fun l c => h2 l c.1,
    fun l c => h3 l c.1, ?_, ?_⟩
  · rintro l ⟨c, _ | b⟩ hs
    · exact f2 l c hs
    · exact absurd hs (Nat.lt_irrefl _)
  · rintro l ⟨c, _ | b⟩ b0 bs hm hs
    · exact f3 l c b0 bs hm hs
    · exact absurd hs (not_small _)
  · rintro l ⟨c, _ | b⟩
    · exact h1 l c
    · simp only [lie_ty]
      iintro %Φ ⟨#Hi, Hro⟩ HΦ
      ihave Hro := lie_roC' I l c _ $$ Hro
      iapply (h1 l c) $$ [$Hi $Hro]
      inext
      iintro %n ⟨-, -⟩
      iapply HΦ
      isplitr
      · ipureintro; intro hs; exact absurd hs (Nat.lt_irrefl _)
      · iintro %hs; exact absurd hs (Nat.lt_irrefl _)
  · intro b bs dq l
    simp only [lie_ty, lie_blank, lie_roC, lie_anyC]
    iintro %Φ ⟨Hl, Hb⟩ HΦ
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    iapply (h4 b bs dq l) $$ [$Hl $Hb]
    inext
    iintro %err ⟨Hb, %hn, Hd⟩
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro
      rintro ⟨c₀, hm, hu, he⟩
      exact hn ⟨c₀.1, hm, hu, (lie_enc hbl he).2⟩
    iintro %he
    ihave ⟨%c, Hd, %hq⟩ := Hd $$ %he
    iexists ((c, none) : I.data.C × Option Bool)
    isplitl [Hd]
    · iapply lie_decC' $$ Hd
    ipureintro
    obtain ⟨hw, hs, hu, huq⟩ := hq
    refine ⟨hw, hs, hu, ?_⟩
    rintro ⟨c₀, f⟩ hm hu' he'
    obtain ⟨hf, he''⟩ := lie_enc hbl he'
    have hf : f = none := hf
    subst hf
    rw [huq c₀ hm hu' he'']
  · rintro l ⟨c, f⟩
    simp only [lie_ty, lie_blank, lie_roC, lie_anyC]
    iintro %Φ Hpre HΦ
    iapply (h5 l c) $$ Hpre
    inext
    iintro %l' ⟨%c', Hd, %hq⟩
    iapply HΦ
    iexists ((c', f) : I.data.C × Option Bool)
    isplitl [Hd]
    · iapply lie_decC' $$ Hd
    ipureintro
    exact ⟨hq.1, hq.2.1, fun h => by rw [hq.2.2 h]⟩

/-- **The lying instance meets `PbOwnedOk`.** -/
theorem lie_ownedOk {I : PbTypeC GF} {O : PbOwned I} (h : PbOwnedOk I O) : PbOwnedOk (lieI I) (lieO I O) := by
  obtain ⟨l1, l2, l3, l4, l5, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun l c E => l1 l c.1 E, l2, fun l c => l3 l c.1, fun l c => l4 l c.1, fun l c => l5 l c.1,
    ?_, ?_, ?_, fun l c => h4 l c.1, fun l c => h5 l c.1, ?_, h7⟩
  · rintro l ⟨c, _ | b⟩ hs
    · exact h1 l c hs
    · exact absurd hs (Nat.lt_irrefl _)
  · rintro l ⟨c, _ | b⟩ hs
    · exact h2 l c hs
    · exact absurd hs (Nat.lt_irrefl _)
  · rintro l ⟨c, _ | b⟩ b0 bs hm hs
    · exact h3 l c b0 bs hm hs
    · exact absurd hs (not_small _)
  · intro b bs dq l
    simp only [lie_ty, lie_blank, lie_roC, lie_anyC]
    iintro %Φ ⟨Hl, Hb⟩ HΦ
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    iapply (h6 b bs dq l) $$ [$Hl $Hb]
    inext
    iintro %err ⟨Hb, %hn, Hd, Ha⟩
    iapply HΦ
    iframe Hb
    isplitr
    · ipureintro
      rintro ⟨c₀, hm, hu, he⟩
      exact hn ⟨c₀.1, hm, hu, (lie_enc hbl he).2⟩
    isplitl [Hd]
    · iintro %he
      ihave ⟨%c, Hd, %hq⟩ := Hd $$ %he
      iexists ((c, none) : I.data.C × Option Bool)
      isplitl [Hd]
      · iapply lie_decC' $$ Hd
      ipureintro
      obtain ⟨hw, hs, hu, huq⟩ := hq
      refine ⟨hw, hs, hu, ?_⟩
      rintro ⟨c₀, f⟩ hm hu' he'
      obtain ⟨hf, he''⟩ := lie_enc hbl he'
      have hf : f = none := hf
      subst hf
      rw [huq c₀ hm hu' he'']
    · iexact Ha

/-- **The lying instance meets `PbMarshalFailOk`**, with the honest `marshals`: attack F's fix does not see it. -/
theorem lie_marshalFailOk {I : PbTypeC GF} {O : PbOwned I} (h : PbMarshalFailOk I O) :
    PbMarshalFailOk (lieI I) (lieO I O) := by
  obtain ⟨ok, fresh, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun c => ok c.1, fun l c => fresh l c.1, fun c => h1 c.1, fun l c => h2 l c.1, ?_, ?_, ?_, ?_,
    fun l c => h7 l c.1, fun l c => h8 l c.1⟩
  · rintro l ⟨c, _ | b⟩
    · exact h3 l c
    · simp only [lie_ty]
      iintro %Φ ⟨#Hi, Hro⟩ HΦ
      ihave Hro := lie_roC' I l c _ $$ Hro
      iapply (h3 l c) $$ [$Hi $Hro]
      inext
      iintro %n ⟨-, -⟩
      iapply HΦ
      isplitr
      · ipureintro; intro hs; exact absurd hs (Nat.lt_irrefl _)
      · iintro %hs; exact absurd hs (Nat.lt_irrefl _)
  · rintro l ⟨c, _ | b⟩ hs
    · exact h4 l c hs
    · exact absurd hs (Nat.lt_irrefl _)
  · rintro l ⟨c, _ | b⟩ b0 bs hs
    · exact h5 l c b0 bs hs
    · exact absurd hs (not_small _)
  · rintro l ⟨c, _ | b⟩ b0 bs hs
    · exact h6 l c b0 bs hs
    · exact absurd hs (not_small _)

/-- The lying wire relation: `w`'s only encoding is `huge`. -/
def lieEnc (I : PbTypeC GF) {W : Type} (toW : I.data.C → W) (w : W) (bs : List w8) : Prop :=
  bs = huge ∧ ∃ c, toW c = w ∧ I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c

/-- **The lying message model**: `T`'s sender, buffers and Go type; no size bound; a received message is `False`. -/
def lieMsg (T : ProtoMsg GF) {W : Type} (wire : T.M → W) (I : PbTypeC GF) (toW : I.data.C → W) : ProtoMsgT GF where
  ty := T.ty
  M := T.M
  tree _ := .leaf #()
  cnt := T.cnt
  enc := some fun m => lieEnc I toW (wire m)
  send := T.send
  recv _ _ := iprop(False)
  recv_persistent _ _ := inferInstance
  blank := T.blank
  own := T.own
  blank_own := T.blank_own

theorem lie_send (I : PbTypeC GF) (O : PbOwned I) (hd : PbHold) (l : Loc) (c : I.data.C) (b : Bool) :
    pbHeld (lieI I) (lieO I O) hd l ((c, some b) : I.data.C × Option Bool) = pbHeld I O hd l c := by
  cases hd <;> rfl

/-- `CodecAtW` of the lying model, at the lying instance. -/
theorem lie_codecAtW {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (ho : PbOwnedOk I O)
    (h : T.CodecAtW wire enc I O toW) :
    (lieMsg T wire I toW).toProtoMsg.CodecAtW wire (lieEnc I toW) (lieI I) (lieO I O) (fun c => toW c.1) := by
  obtain ⟨hty, -, hsend, hbl, hown, -, hwo⟩ := h
  refine ⟨hty, ?_, ?_, hbl, hown, ?_, ?_⟩
  · rintro w bs ⟨rfl, c, h1, h2, h3⟩
    exact ⟨(c, some true), h1, h2, h3, rfl⟩
  · intro l m
    show T.send l m ⊢ _
    iintro H
    ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hsend l m) $$ H
    icases (pbHeld_ufValid_keep I O ho hd l c) $$ Hh with ⟨Hh, %hu⟩
    iexists hd, ((c, some true) : I.data.C × Option Bool)
    rw [lie_send]
    isplitr
    · ipureintro
      exact ⟨Hp.1, fun hm => ⟨rfl, c, Hp.1, hm, hu⟩, fun hw => absurd hw (Nat.lt_irrefl _)⟩
    iframe
  · -- the premise "`c` is the only content with this encoding" fails: the witness has two copies
    rintro l ⟨c, f⟩ hu huq ⟨he, c1, hw1, hm1, hu1⟩ m hm
    exfalso
    have e1 := huq (c1, some true) hm1 hu1 he.symm
    have e2 := huq (c1, some false) hm1 hu1 he.symm
    have e := congrArg (fun x : I.data.C × Option Bool => x.2) (e1.trans e2.symm)
    exact absurd e (by simp)
  · intro m m' hw
    obtain ⟨-, -, h3, -, -⟩ := hwo m m' hw
    exact ⟨rfl, rfl, h3, fun _ => .rfl, fun _ => .rfl⟩

/-- **The lying model is `CodecOk`**, through `PbMarshalFailOk`. -/
theorem lieMsg_codecOk {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hf : PbMarshalFailOk I O) (h : T.CodecAtW wire enc I O toW) :
    (lieMsg T wire I toW).toProtoMsg.CodecOk :=
  ⟨W, wire, lieEnc I toW, lieI I, lieO I O, fun c => toW c.1, rfl, lie_codecOk hc, lie_ownedOk ho,
    .inl (lie_marshalFailOk hf), lie_codecAtW ho h⟩

/-- **The lying model is `CodecOk`**, through `SendMarshalsW`. -/
theorem lieMsg_codecOk_marshals {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hs : T.SendMarshalsW wire enc I O toW) (h : T.CodecAtW wire enc I O toW) :
    (lieMsg T wire I toW).toProtoMsg.CodecOk := by
  refine ⟨W, wire, lieEnc I toW, lieI I, lieO I O, fun c => toW c.1, rfl, lie_codecOk hc, lie_ownedOk ho,
    .inr ?_, lie_codecAtW ho h⟩
  intro l m
  show T.send l m ⊢ _
  iintro H
  ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hs l m) $$ H
  icases (pbHeld_ufValid_keep I O ho hd l c) $$ Hh with ⟨Hh, %hu⟩
  iexists hd, ((c, some true) : I.data.C × Option Bool)
  rw [lie_send]
  isplitr
  · ipureintro
    exact ⟨Hp.1, Hp.2.1, ⟨rfl, c, Hp.1, Hp.2.1, hu⟩, fun hw => absurd hw (Nat.lt_irrefl _)⟩
  iframe

/-! ## The same for a stream's messages -/

/-- **The lying message model**: `T`'s sender, buffers and Go type; no size bound; a received message is `False`. -/
def s_lieMsg (T : StreamMsg GF) {W : Type} (wire : T.M → W) (I : PbTypeC GF) (toW : I.data.C → W) : StreamMsgT GF where
  ty := T.ty
  M := T.M
  tree _ := .leaf #()
  cnt := T.cnt
  enc := some fun m => lieEnc I toW (wire m)
  send := T.send
  recv _ _ := iprop(False)
  own := T.own

/-- `CodecAtW` of the lying model, at the lying instance. -/
theorem s_lie_codecAtW {T : StreamMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (ho : PbOwnedOk I O)
    (h : T.CodecAtW wire enc I O toW) :
    (s_lieMsg T wire I toW).toStreamMsg.CodecAtW wire (lieEnc I toW) (lieI I) (lieO I O) (fun c => toW c.1) := by
  obtain ⟨hty, -, hsend, hown, -, hwo⟩ := h
  refine ⟨hty, ?_, ?_, hown, ?_, ?_⟩
  · rintro w bs ⟨rfl, c, h1, h2, h3⟩
    exact ⟨(c, some true), h1, h2, h3, rfl⟩
  · intro l m
    show T.send l m ⊢ _
    iintro H
    ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hsend l m) $$ H
    icases (pbHeld_ufValid_keep I O ho hd l c) $$ Hh with ⟨Hh, %hu⟩
    iexists hd, ((c, some true) : I.data.C × Option Bool)
    rw [lie_send]
    isplitr
    · ipureintro
      exact ⟨Hp.1, fun hm => ⟨rfl, c, Hp.1, hm, hu⟩, fun hw => absurd hw (Nat.lt_irrefl _)⟩
    iframe
  · -- the premise "`c` is the only content with this encoding" fails: the witness has two copies
    rintro l ⟨c, f⟩ hu huq ⟨he, c1, hw1, hm1, hu1⟩ m hm
    exfalso
    have e1 := huq (c1, some true) hm1 hu1 he.symm
    have e2 := huq (c1, some false) hm1 hu1 he.symm
    have e := congrArg (fun x : I.data.C × Option Bool => x.2) (e1.trans e2.symm)
    exact absurd e (by simp)
  · intro m m' hw
    obtain ⟨-, -, h3, -⟩ := hwo m m' hw
    exact ⟨rfl, rfl, h3, fun _ => .rfl⟩

/-- **The lying model is `CodecOk`**, through `PbMarshalFailOk`. -/
theorem s_lieMsg_codecOk {T : StreamMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hf : PbMarshalFailOk I O) (h : T.CodecAtW wire enc I O toW) :
    (s_lieMsg T wire I toW).toStreamMsg.CodecOk :=
  ⟨W, wire, lieEnc I toW, lieI I, lieO I O, fun c => toW c.1, rfl, lie_codecOk hc, lie_ownedOk ho,
    .inl (lie_marshalFailOk hf), s_lie_codecAtW ho h⟩

/-- **The lying model is `CodecOk`**, through `SendMarshalsW`. -/
theorem s_s_lieMsg_codecOk_marshals {T : StreamMsg GF} {W : Type} {wire : T.M → W} {enc : W → List w8 → Prop}
    {I : PbTypeC GF} {O : PbOwned I} {toW : I.data.C → W} (hc : PbCodecOk I) (ho : PbOwnedOk I O)
    (hs : T.SendMarshalsW wire enc I O toW) (h : T.CodecAtW wire enc I O toW) :
    (s_lieMsg T wire I toW).toStreamMsg.CodecOk := by
  refine ⟨W, wire, lieEnc I toW, lieI I, lieO I O, fun c => toW c.1, rfl, lie_codecOk hc, lie_ownedOk ho,
    .inr ?_, s_lie_codecAtW ho h⟩
  intro l m
  show T.send l m ⊢ _
  iintro H
  ihave ⟨%hd, %c, %Hp, Hh, Hw⟩ := (hs l m) $$ H
  icases (pbHeld_ufValid_keep I O ho hd l c) $$ Hh with ⟨Hh, %hu⟩
  iexists hd, ((c, some true) : I.data.C × Option Bool)
  rw [lie_send]
  isplitr
  · ipureintro
    exact ⟨Hp.1, Hp.2.1, ⟨rfl, c, Hp.1, Hp.2.1, hu⟩, fun hw => absurd hw (Nat.lt_irrefl _)⟩
  iframe

/-- **The repair excludes it**: with `I.data.size c < 2 ^ 63` in the send clause, at whatever instance `I'`, no message
of the lying model can be sent (its encodings have `2 ^ 63` bytes). -/
theorem lie_fixed {T : ProtoMsg GF} {W : Type} {wire : T.M → W} {I : PbTypeC GF} {toW : I.data.C → W}
    (I' : PbTypeC GF) (Q : Loc → PbHold → I'.data.C → IProp GF) (l : Loc) (m : T.M)
    (h : (lieMsg T wire I toW).send l m ⊢ ∃ (hd : PbHold) (c : I'.data.C),
      ⌜I'.data.marshals (I'.data.modelOf c) ∧ I'.data.ufValid c ∧ lieEnc I toW (wire m) (pbEncC I' c) ∧
        I'.data.size c < 2 ^ 63⌝ ∗ Q l hd c) : (lieMsg T wire I toW).send l m ⊢ False := by
  refine h.trans ?_
  iintro ⟨%hd, %c, %Hp, -⟩
  obtain ⟨hm, hu, ⟨he, -⟩, hs⟩ := Hp
  exfalso
  have hl := I'.encd.enc_ok c hm hu hs
  have h2 : (pbEncC I' c).length = 2 ^ 63 := by rw [he]; exact List.length_replicate
  have h3 : (pbEncC I' c).length = I'.data.size c := hl.2
  omega

end lie

end axiomcx.grpccodecok
end EtcdGrove
end Perennial
