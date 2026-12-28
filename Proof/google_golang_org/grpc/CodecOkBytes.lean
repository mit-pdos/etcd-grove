/-
**What `CodecOk` says of the bytes a converted message model puts on the wire, and that its reply can be bounded**
(K-a2's repair, 2026-12-28; `notes/axiom-review/grpc-codecok-switch.md`). Theorems, no trusted text.

- `ProtoMsg.CodecOk.size_keeps`, `ProtoMsg.CodecOk.append_enc` (and the streams'): whatever a sender of a converted model
  holds, at every size, the generated `PbModelSize(false)` gives it back, and if the cached `PbModelAppend` that follows
  returns `nil`, the bytes it appended are one of the model's own encodings (`T.enc`). So a model whose encodings are not
  what Go writes is one whose sends never succeed in Go.
- `ProtoMsg.CodecOk.bounded` (and the streams'): beside every converted model there is one with the same wire part that
  bounds every message it sends by `n < grpcMsgMax`, and it sends every message the first one sends whose content's size
  is at most `n`. So `grpcRepliesBounded` can be met by a table with converted replies, with replies sent under it.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcRun
public import Proof.google_golang_org.grpc.InvGrpcCodec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section codec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The generated `PbModelSize(false)` gives a sender's message back. -/
theorem ProtoMsg.CodecOk.size_keeps {T : ProtoMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; T.send l m }} := by
  obtain ⟨W, wire, enc, I, O, toW, -, -, -, hx, hty, -, hsend, -⟩ := h
  have hx1 : ∃ Q, PbExactOk I O Q := by
    rcases hx with hx | ⟨hx, -⟩
    · exact ⟨_, hx⟩
    · exact ⟨_, hx⟩
  obtain ⟨Q, hs, -⟩ := hx1
  rw [← hty]
  iintro %Φ ⟨Hi, Hm⟩ HΦ
  ihave ⟨%hd, %c, -, Hh, Hw⟩ := (hsend l m) $$ Hm
  iapply (hs hd l c) $$ [$Hi $Hh]
  inext
  iintro %n Hh
  iapply HΦ
  iapply Hw $$ Hh

/-- **What Go's marshal appends is one of the model's encodings, at every size**: if the generated cached
`PbModelAppend` returns `nil` on a sender's message. -/
theorem ProtoMsg.CodecOk.append_enc {T : ProtoMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) (b : GoSlice)
    (bs : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        T.send l m ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ bs' : List w8, b' ↦* (bs ++ bs') ∗
          ⌜∃ e, T.enc = some e ∧ e m bs'⌝) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he, -, -, hx, hty, -, hsend, -⟩ := h
  rw [← hty]
  rcases hx with ⟨-, ha⟩ | ⟨⟨-, ha⟩, hsm⟩
  · iintro %Φ ⟨Hi, Hm, Hb, Hc⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsend l m) $$ Hm
    iapply (ha hd l c b bs) $$ [$Hi $Hh $Hb $Hc]
    inext
    iintro %b' %err ⟨Hh, Hr⟩
    iapply HΦ
    isplitl [Hh Hw]
    · iapply Hw $$ Hh
    iintro %hn
    ihave ⟨Hb, -, %hq⟩ := Hr $$ %hn
    iexists (pbEncC I c)
    isplitl [Hb]
    · iexact Hb
    ipureintro; exact ⟨_, he, hp.2.1 hq⟩
  · iintro %Φ ⟨Hi, Hm, Hb, Hc⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsm l m) $$ Hm
    iapply (ha hd l c b bs) $$ [$Hi $Hh $Hb $Hc]
    inext
    iintro %b' %err ⟨Hh, Hr⟩
    iapply HΦ
    isplitl [Hh Hw]
    · iapply Hw $$ Hh
    iintro %hn
    ihave ⟨Hb, -, -⟩ := Hr $$ %hn
    iexists (pbEncC I c)
    isplitl [Hb]
    · iexact Hb
    ipureintro; exact ⟨_, he, hp.2.2.1⟩

/-- **Beside every converted model there is one that bounds what it sends** by `n < grpcMsgMax`, with the same wire part;
it sends whatever the first one's instance holds at a content of size at most `n`. -/
theorem ProtoMsgT.CodecOk.bounded {T : ProtoMsgT GF} (h : T.toProtoMsg.CodecOk) (n : Nat) (hn : n < grpcMsgMax) :
    ∃ T' : ProtoMsgT GF, T'.toProtoMsg.CodecOk ∧ T'.toProtoMsg.wire = T.toProtoMsg.wire ∧ T'.SendBounded ∧
      ∃ (I : PbTypeC GF) (O : PbOwned I) (W : Type) (toW : I.data.C → W) (w : T'.M → W),
        (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C), pbHeld I O hd l c) ∧
        ∀ (hd : PbHold) (l : Loc) (c : I.data.C) (m : T'.M), toW c = w m → I.data.marshals (I.data.modelOf c) →
          (∃ e, T'.enc = some e ∧ e m (pbEncC I c)) → I.data.size c ≤ n → pbHeld I O hd l c ⊢ T'.send l m := by
  obtain ⟨W, wire, enc, I, O, toW, he, hc, ho, hx, h1, h2, h3, h4, h5, h6, hwo⟩ := h
  have hx1 : PbExactOk I O (fun _ => True) := by
    rcases hx with hx | ⟨hx, -⟩
    · exact hx.mono fun _ _ => trivial
    · exact hx
  let T' : ProtoMsgT GF := { T with
    wireLen := fun _ => n
    send := fun l m => iprop(∃ (hd : PbHold) (c : I.data.C),
      ⌜toW c = wire m ∧ I.data.marshals (I.data.modelOf c) ∧ enc (wire m) (pbEncC I c) ∧ I.data.size c ≤ n⌝ ∗
        pbHeld I O hd l c) }
  have hs : T'.toProtoMsg.SendMarshalsW wire enc I O toW := by
    intro l m
    iintro ⟨%hd, %c, %hp, Hh⟩
    iexists hd, c
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, fun _ => hp.2.2.2⟩
    isplitl [Hh]
    · iexact Hh
    iintro Hh
    iexists hd, c
    isplitr
    · ipureintro; exact hp
    iexact Hh
  refine ⟨T', ⟨W, wire, enc, I, O, toW, he, hc, ho, .inr ⟨hx1, hs⟩, ?_⟩, rfl, ?_, I, O, W, toW, wire, ?_, ?_⟩
  · refine ⟨h1, h2, ProtoMsg.sendMarshalsW_send hs, h4, h5, h6, ?_⟩
    intro m m' hw
    obtain ⟨g1, -, -, g4, g5⟩ := hwo m m' hw
    refine ⟨g1, rfl, fun l => ?_, g4, g5⟩
    show iprop(∃ (hd : PbHold) (c : I.data.C), _ ∗ _) ⊣⊢ iprop(∃ (hd : PbHold) (c : I.data.C), _ ∗ _)
    rw [hw]
    exact .rfl
  · intro l m
    iintro -
    ipureintro; exact hn
  · intro l m
    iintro Hm
    ihave ⟨%hd, %c, -, Hh, -⟩ := (h3 l m) $$ Hm
    iexists hd, c
    iexact Hh
  · rintro hd l c m h1' h2' ⟨e, he', h3'⟩ h4'
    have : e = fun m => enc (wire m) := (Option.some.inj (he.symm.trans he')).symm
    subst this
    iintro Hh
    iexists hd, c
    isplitr
    · ipureintro; exact ⟨h1', h2', h3', h4'⟩
    iexact Hh

/-- The generated `PbModelSize(false)` gives a sender's message back. -/
theorem StreamMsg.CodecOk.size_keeps {T : StreamMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; T.send l m }} := by
  obtain ⟨W, wire, enc, I, O, toW, -, -, -, hx, hty, -, hsend, -⟩ := h
  have hx1 : ∃ Q, PbExactOk I O Q := by
    rcases hx with hx | ⟨hx, -⟩
    · exact ⟨_, hx⟩
    · exact ⟨_, hx⟩
  obtain ⟨Q, hs, -⟩ := hx1
  rw [← hty]
  iintro %Φ ⟨Hi, Hm⟩ HΦ
  ihave ⟨%hd, %c, -, Hh, Hw⟩ := (hsend l m) $$ Hm
  iapply (hs hd l c) $$ [$Hi $Hh]
  inext
  iintro %n Hh
  iapply HΦ
  iapply Hw $$ Hh

/-- **What Go's marshal appends is one of the model's encodings, at every size**: if the generated cached
`PbModelAppend` returns `nil` on a sender's message. -/
theorem StreamMsg.CodecOk.append_enc {T : StreamMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) (b : GoSlice)
    (bs : List w8) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        T.send l m ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ bs' : List w8, b' ↦* (bs ++ bs') ∗
          ⌜∃ e, T.enc = some e ∧ e m bs'⌝) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he, -, -, hx, hty, -, hsend, -⟩ := h
  rw [← hty]
  rcases hx with ⟨-, ha⟩ | ⟨⟨-, ha⟩, hsm⟩
  · iintro %Φ ⟨Hi, Hm, Hb, Hc⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsend l m) $$ Hm
    iapply (ha hd l c b bs) $$ [$Hi $Hh $Hb $Hc]
    inext
    iintro %b' %err ⟨Hh, Hr⟩
    iapply HΦ
    isplitl [Hh Hw]
    · iapply Hw $$ Hh
    iintro %hn
    ihave ⟨Hb, -, %hq⟩ := Hr $$ %hn
    iexists (pbEncC I c)
    isplitl [Hb]
    · iexact Hb
    ipureintro; exact ⟨_, he, hp.2.1 hq⟩
  · iintro %Φ ⟨Hi, Hm, Hb, Hc⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsm l m) $$ Hm
    iapply (ha hd l c b bs) $$ [$Hi $Hh $Hb $Hc]
    inext
    iintro %b' %err ⟨Hh, Hr⟩
    iapply HΦ
    isplitl [Hh Hw]
    · iapply Hw $$ Hh
    iintro %hn
    ihave ⟨Hb, -, -⟩ := Hr $$ %hn
    iexists (pbEncC I c)
    isplitl [Hb]
    · iexact Hb
    ipureintro; exact ⟨_, he, hp.2.2.1⟩

/-- **Beside every converted model there is one that bounds what it sends** by `n < grpcMsgMax`, with the same wire part;
it sends whatever the first one's instance holds at a content of size at most `n`. -/
theorem StreamMsgT.CodecOk.bounded {T : StreamMsgT GF} (h : T.toStreamMsg.CodecOk) (n : Nat) (hn : n < grpcMsgMax) :
    ∃ T' : StreamMsgT GF, T'.toStreamMsg.CodecOk ∧ T'.toStreamMsg.wire = T.toStreamMsg.wire ∧ T'.SendBounded ∧
      ∃ (I : PbTypeC GF) (O : PbOwned I) (W : Type) (toW : I.data.C → W) (w : T'.M → W),
        (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C), pbHeld I O hd l c) ∧
        ∀ (hd : PbHold) (l : Loc) (c : I.data.C) (m : T'.M), toW c = w m → I.data.marshals (I.data.modelOf c) →
          (∃ e, T'.enc = some e ∧ e m (pbEncC I c)) → I.data.size c ≤ n → pbHeld I O hd l c ⊢ T'.send l m := by
  obtain ⟨W, wire, enc, I, O, toW, he, hc, ho, hx, h1, h2, h3, h5, h6, hwo⟩ := h
  have hx1 : PbExactOk I O (fun _ => True) := by
    rcases hx with hx | ⟨hx, -⟩
    · exact hx.mono fun _ _ => trivial
    · exact hx
  let T' : StreamMsgT GF := { T with
    wireLen := fun _ => n
    send := fun l m => iprop(∃ (hd : PbHold) (c : I.data.C),
      ⌜toW c = wire m ∧ I.data.marshals (I.data.modelOf c) ∧ enc (wire m) (pbEncC I c) ∧ I.data.size c ≤ n⌝ ∗
        pbHeld I O hd l c) }
  have hs : T'.toStreamMsg.SendMarshalsW wire enc I O toW := by
    intro l m
    iintro ⟨%hd, %c, %hp, Hh⟩
    iexists hd, c
    isplitr
    · ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, fun _ => hp.2.2.2⟩
    isplitl [Hh]
    · iexact Hh
    iintro Hh
    iexists hd, c
    isplitr
    · ipureintro; exact hp
    iexact Hh
  refine ⟨T', ⟨W, wire, enc, I, O, toW, he, hc, ho, .inr ⟨hx1, hs⟩, ?_⟩, rfl, ?_, I, O, W, toW, wire, ?_, ?_⟩
  · refine ⟨h1, h2, ?_, h5, h6, ?_⟩
    · intro l m
      iintro H
      ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hs l m) $$ H
      iexists hd, c
      isplitr
      · ipureintro; exact ⟨hp.1, fun _ => hp.2.2.1, hp.2.2.2⟩
      isplitl [Hh]
      · iexact Hh
      · iexact Hw
    intro m m' hw
    obtain ⟨g1, -, -, g4⟩ := hwo m m' hw
    refine ⟨g1, rfl, fun l => ?_, g4⟩
    show iprop(∃ (hd : PbHold) (c : I.data.C), _ ∗ _) ⊣⊢ iprop(∃ (hd : PbHold) (c : I.data.C), _ ∗ _)
    rw [hw]
    exact .rfl
  · intro l m
    iintro -
    ipureintro; exact hn
  · intro l m
    iintro Hm
    ihave ⟨%hd, %c, -, Hh, -⟩ := (h3 l m) $$ Hm
    iexists hd, c
    iexact Hh
  · rintro hd l c m h1' h2' ⟨e, he', h3'⟩ h4'
    have : e = fun m => enc (wire m) := (Option.some.inj (he.symm.trans he')).symm
    subst this
    iintro Hh
    iexists hd, c
    isplitr
    · ipureintro; exact ⟨h1', h2', h3', h4'⟩
    iexact Hh

end codec

end EtcdGrove
end Perennial
