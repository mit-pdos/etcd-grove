/-
**What `CodecOk` says of the bytes a converted message model puts on the wire, and that its reply can be bounded**
(K-a2's repair, 2026-12-28; `notes/axiom-review/grpc-codecok-switch.md`). Theorems, no trusted text.

- `ProtoMsg.CodecOk.marshal_enc` (and the stream's): whatever a sender of a converted model holds, at every size, if the generated
  `PbModelSize(false)` and then the cached `PbModelAppend` return `nil`, the bytes appended are one of the model's own
  encodings (`T.enc`), and the sender has its message back. So a model whose encodings are not what Go writes is one whose
  sends never succeed in Go.
- `ProtoMsg.CodecOk.unmarshal_recv` (and the stream's): Go's decode of one of the model's encodings returns `nil` and
  leaves the model's `recv`. So a model whose `recv` is false is one whose encodings Go never decodes.
- `ProtoMsg.CodecOk.bounded` (and the streams'): beside every converted model there is one with the same wire part that
  bounds every message it sends by `n < grpcMsgMax`, and it sends every message the first one sends whose content's size
  is at most `n`. So `SendBounded` can be met by a table with converted replies, with replies sent under it.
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

/-- (Proof device only: what the two forms have in common.) `F h l c`: the message, held as `h`, as `PbModelSize(false)` leaves
it (its size caches just written). The instance's proof names it; the append may rely on it. -/
def PbExactOkF (I : PbTypeC GF) (O : PbOwned I) (Q : I.data.C → Prop) : Prop :=
  ∃ F : PbHold → Loc → I.data.C → IProp GF,
  -- it is the message still
  (∀ (h : PbHold) (l : Loc) (c : I.data.C), F h l c ⊢ pbHeld I O h l c) ∧
  -- `PbModelSize(false)`, on a message held in any state, gives it
  (∀ (h : PbHold) (l : Loc) (c : I.data.C),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ pbHeld I O h l c }}
      (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelSize")) (Val #false))
    {{ (n : w64), RET #n; F h l c }}) ∧
  -- `PbModelAppend(b, true)` on it: if `nil`, `c`'s encoding was appended
  (∀ (h : PbHold) (l : Loc) (c : I.data.C) (b : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ F h l c ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
      (App (App (Val (l @!! go.GoType.PointerType I.data.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
    {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
        pbHeld I O h l c ∗
        (⌜err = GoInterface.nil⌝ -∗
          b' ↦* (bs ++ pbEncC I c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ ⌜Q c⌝) }})

/-- The accepted form gives this one: every type converted stays converted, its proof unchanged. -/
theorem PbExactOk.toF {I : PbTypeC GF} {O : PbOwned I} {Q : I.data.C → Prop} (h : PbExactOk I O Q) :
    PbExactOkF I O Q :=
  ⟨pbHeld I O, fun _ _ _ => .rfl, h.1, h.2⟩

/-- The four-clause form gives it, forgetting the middle call. -/
theorem PbExactSeqOk.toF {I : PbTypeC GF} {O : PbOwned I} {Q : I.data.C → Prop} (h : PbExactSeqOk I O Q) :
    PbExactOkF I O Q := by
  obtain ⟨F, h1, h2, -, h4⟩ := h
  exact ⟨F, h1, h2, h4⟩

/-- **What Go's marshal writes is one of the model's encodings, at every size**: the generated `PbModelSize(false)` on a sender's
message leaves some `S`, from which the cached `PbModelAppend` gives the message back; if it returns `nil`, the bytes it appended are one
of the model's encodings. -/
theorem ProtoMsg.CodecOk.marshal_enc {T : ProtoMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) :
    ∃ S : IProp GF,
      ({{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m }}
        (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; S }}) ∧
      ∀ (b : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ S ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
          T.send l m ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ bs' : List w8, b' ↦* (bs ++ bs') ∗
            ⌜∃ e, T.enc = some e ∧ e m bs'⌝) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he, -, -, -, -, hx, hty, -, hsend, -⟩ := h
  rw [← hty]
  have key : ∃ Q, PbExactOkF I O Q ∧ (T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C),
      ⌜Q c → enc (wire m) (pbEncC I c)⌝ ∗ pbHeld I O hd l c ∗ (pbHeld I O hd l c -∗ T.send l m)) := by
    rcases hx with hx | hx
    · refine ⟨_, hx.toF, ?_⟩
      iintro Hm
      ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsend l m) $$ Hm
      iexists hd, c
      iframe
      ipureintro; exact hp.2.1
    · obtain ⟨hx, hsm⟩ : PbExactOkF I O (fun _ => True) ∧ T.SendMarshalsW wire enc I O toW :=
        hx.elim (fun h => ⟨h.1.toF, h.2⟩) (fun h => ⟨h.1.toF, h.2⟩)
      refine ⟨_, hx, ?_⟩
      iintro Hm
      ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsm l m) $$ Hm
      iexists hd, c
      iframe
      ipureintro; exact fun _ => hp.2.2.1
  obtain ⟨Q, ⟨F, -, hs, ha⟩, hsnd⟩ := key
  refine ⟨iprop(∃ (hd : PbHold) (c : I.data.C), ⌜Q c → enc (wire m) (pbEncC I c)⌝ ∗ F hd l c ∗
    (pbHeld I O hd l c -∗ T.send l m)), ?_, ?_⟩
  · iintro %Φ ⟨Hi, Hm⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := hsnd $$ Hm
    iapply (hs hd l c) $$ [$Hi $Hh]
    inext
    iintro %n Hh
    iapply HΦ
    iexists hd, c
    iframe
    ipureintro; exact hp
  · intro b bs
    iintro %Φ ⟨Hi, ⟨%hd, %c, %hp, Hh, Hw⟩, Hb, Hc⟩ HΦ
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
    ipureintro; exact ⟨_, he, hp hq⟩

/-- **What Go's decode of a model's encoding leaves is that model's receiver's message**, at every converted model: the
generated `PbModelUnmarshal` of any bytes `T.enc` names for `m`, into an owned message in any state, returns `nil`, and
`recv` holds. So `CodecAtW`'s receive clause is never vacuous on what a sender sent: its premise, that the decoded content
is the only one with its encoding, is what the decode's contract gives (`PbOwnedOk`: the decoded content is every
marshaling content with those bytes, at any size). A model that says less of what it receives than it can prove (say
`False`), by an instance with several contents of one encoding, is one whose decode Go never finishes. -/
theorem ProtoMsg.CodecOk.unmarshal_recv {T : ProtoMsg GF} (h : T.CodecOk) {e : T.M → List w8 → Prop}
    (he : T.enc = some e) (l : Loc) (m : T.M) (b : GoSlice) (bs : List w8) (dq : DFrac) (hm : e m bs) :
    {{ T.own l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ RET #(GoInterface.nil); b ↦*{dq} bs ∗ |={⊤}=> (T.recv l m ∗ T.recvOwn l m) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he', -, -, -, ho, -, hty, hsnd, -, -, hown, hrecv, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hu, -⟩ := ho
  have hee : e = fun m => enc (wire m) := Option.some.inj (he.symm.trans he')
  subst hee
  obtain ⟨c₁, hw, hms, huf, hbs⟩ := hsnd (wire m) bs hm
  rw [← hty]
  iintro %Φ ⟨Ho, Hb⟩ HΦ
  ihave Ho := (hown l).1 $$ Ho
  iapply (hu b bs dq l) $$ [$Ho $Hb]
  inext
  iintro %err ⟨Hb, %hn, Hd, -⟩
  have hnil : err = GoInterface.nil := hn ⟨c₁, hms, huf, hbs⟩
  subst hnil
  ihave ⟨%c, Hd, %hq⟩ := Hd $$ %rfl
  obtain ⟨-, -, hufc, huq⟩ := hq
  iapply HΦ
  isplitl [Hb]
  · iexact Hb
  have hcc : c = c₁ := huq c₁ hms huf hbs
  iapply (hrecv l c hufc (fun c₀ h1 h2 h3 => (huq c₀ h1 h2 (by rw [h3, hcc]; exact hbs)).symm)
    (by rw [hcc, hw, ← hbs]; exact hm) m (by rw [hcc, hw])) $$ Hd

/-- **Beside every converted model there is one that bounds what it sends** by `n < grpcMsgMax`, with the same wire part;
it sends whatever the first one's instance holds at a content of size at most `n`. -/
theorem ProtoMsgT.CodecOk.bounded {T : ProtoMsgT GF} (h : T.toProtoMsg.CodecOk) (n : Nat) (hn : n < grpcMsgMax) :
    ∃ T' : ProtoMsgT GF, T'.toProtoMsg.CodecOk ∧ T'.toProtoMsg.wire = T.toProtoMsg.wire ∧ T'.SendBounded ∧
      ∃ (I : PbTypeC GF) (O : PbOwned I) (W : Type) (toW : I.data.C → W) (w : T'.M → W),
        (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C), pbHeld I O hd l c) ∧
        ∀ (hd : PbHold) (l : Loc) (c : I.data.C) (m : T'.M), toW c = w m → I.data.marshals (I.data.modelOf c) →
          (∃ e, T'.enc = some e ∧ e m (pbEncC I c)) → I.data.size c ≤ n → pbHeld I O hd l c ⊢ T'.send l m := by
  obtain ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, hx, h1, h2, h3, h4, h5, h6, hwo⟩ := h
  have hx1 : PbExactOk I O (fun _ => True) ∨ PbExactSeqOk I O (fun _ => True) := by
    rcases hx with hx | ⟨hx, -⟩ | ⟨hx, -⟩
    · exact .inl (hx.mono fun _ _ => trivial)
    · exact .inl hx
    · exact .inr hx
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
  refine ⟨T', ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (hx1.imp (fun h => ⟨h, hs⟩) (fun h => ⟨h, hs⟩)), ?_⟩, rfl, ?_, I, O, W, toW, wire, ?_, ?_⟩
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

/-- **What Go's marshal writes is one of the model's encodings, at every size**: the generated `PbModelSize(false)` on a sender's
message leaves some `S`, from which the cached `PbModelAppend` gives the message back; if it returns `nil`, the bytes it appended are one
of the model's encodings. -/
theorem StreamMsg.CodecOk.marshal_enc {T : StreamMsg GF} (h : T.CodecOk) (l : Loc) (m : T.M) :
    ∃ S : IProp GF,
      ({{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ T.send l m }}
        (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelSize")) (Val #false))
      {{ (n : w64), RET #n; S }}) ∧
      ∀ (b : GoSlice) (bs : List w8),
      {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ S ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
        (App (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelAppend")) (Val #b)) (Val #true))
      {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
          T.send l m ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ bs' : List w8, b' ↦* (bs ++ bs') ∗
            ⌜∃ e, T.enc = some e ∧ e m bs'⌝) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he, -, -, -, -, hx, hty, -, hsend, -⟩ := h
  rw [← hty]
  have key : ∃ Q, PbExactOkF I O Q ∧ (T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C),
      ⌜Q c → enc (wire m) (pbEncC I c)⌝ ∗ pbHeld I O hd l c ∗ (pbHeld I O hd l c -∗ T.send l m)) := by
    rcases hx with hx | hx
    · refine ⟨_, hx.toF, ?_⟩
      iintro Hm
      ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsend l m) $$ Hm
      iexists hd, c
      iframe
      ipureintro; exact hp.2.1
    · obtain ⟨hx, hsm⟩ : PbExactOkF I O (fun _ => True) ∧ T.SendMarshalsW wire enc I O toW :=
        hx.elim (fun h => ⟨h.1.toF, h.2⟩) (fun h => ⟨h.1.toF, h.2⟩)
      refine ⟨_, hx, ?_⟩
      iintro Hm
      ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := (hsm l m) $$ Hm
      iexists hd, c
      iframe
      ipureintro; exact fun _ => hp.2.2.1
  obtain ⟨Q, ⟨F, -, hs, ha⟩, hsnd⟩ := key
  refine ⟨iprop(∃ (hd : PbHold) (c : I.data.C), ⌜Q c → enc (wire m) (pbEncC I c)⌝ ∗ F hd l c ∗
    (pbHeld I O hd l c -∗ T.send l m)), ?_, ?_⟩
  · iintro %Φ ⟨Hi, Hm⟩ HΦ
    ihave ⟨%hd, %c, %hp, Hh, Hw⟩ := hsnd $$ Hm
    iapply (hs hd l c) $$ [$Hi $Hh]
    inext
    iintro %n Hh
    iapply HΦ
    iexists hd, c
    iframe
    ipureintro; exact hp
  · intro b bs
    iintro %Φ ⟨Hi, ⟨%hd, %c, %hp, Hh, Hw⟩, Hb, Hc⟩ HΦ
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
    ipureintro; exact ⟨_, he, hp hq⟩

/-- **What Go's decode of a model's encoding leaves is that model's receiver's message**, at every converted model: the
generated `PbModelUnmarshal` of any bytes `T.enc` names for `m`, into an owned message in any state, returns `nil`, and
`recv` holds. So `CodecAtW`'s receive clause is never vacuous on what a sender sent: its premise, that the decoded content
is the only one with its encoding, is what the decode's contract gives (`PbOwnedOk`: the decoded content is every
marshaling content with those bytes, at any size). A model that says less of what it receives than it can prove (say
`False`), by an instance with several contents of one encoding, is one whose decode Go never finishes. -/
theorem StreamMsg.CodecOk.unmarshal_recv {T : StreamMsg GF} (h : T.CodecOk) {e : T.M → List w8 → Prop}
    (he : T.enc = some e) (l : Loc) (m : T.M) (b : GoSlice) (bs : List w8) (dq : DFrac) (hm : e m bs) :
    {{ T.own l ∗ b ↦*{dq} bs }}
      (App (Val (l @!! go.GoType.PointerType T.ty @!! go!"PbModelUnmarshal")) (Val #b))
    {{ RET #(GoInterface.nil); b ↦*{dq} bs ∗ |={⊤}=> (T.recv l m) }} := by
  obtain ⟨W, wire, enc, I, O, toW, he', -, -, -, ho, -, hty, hsnd, -, hown, hrecv, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hu, -⟩ := ho
  have hee : e = fun m => enc (wire m) := Option.some.inj (he.symm.trans he')
  subst hee
  obtain ⟨c₁, hw, hms, huf, hbs⟩ := hsnd (wire m) bs hm
  rw [← hty]
  iintro %Φ ⟨Ho, Hb⟩ HΦ
  ihave Ho := (hown l).1 $$ Ho
  iapply (hu b bs dq l) $$ [$Ho $Hb]
  inext
  iintro %err ⟨Hb, %hn, Hd, -⟩
  have hnil : err = GoInterface.nil := hn ⟨c₁, hms, huf, hbs⟩
  subst hnil
  ihave ⟨%c, Hd, %hq⟩ := Hd $$ %rfl
  obtain ⟨-, -, hufc, huq⟩ := hq
  iapply HΦ
  isplitl [Hb]
  · iexact Hb
  have hcc : c = c₁ := huq c₁ hms huf hbs
  iapply (hrecv l c hufc (fun c₀ h1 h2 h3 => (huq c₀ h1 h2 (by rw [h3, hcc]; exact hbs)).symm)
    (by rw [hcc, hw, ← hbs]; exact hm) m (by rw [hcc, hw])) $$ Hd

/-- **Beside every converted model there is one that bounds what it sends** by `n < grpcMsgMax`, with the same wire part;
it sends whatever the first one's instance holds at a content of size at most `n`. -/
theorem StreamMsgT.CodecOk.bounded {T : StreamMsgT GF} (h : T.toStreamMsg.CodecOk) (n : Nat) (hn : n < grpcMsgMax) :
    ∃ T' : StreamMsgT GF, T'.toStreamMsg.CodecOk ∧ T'.toStreamMsg.wire = T.toStreamMsg.wire ∧ T'.SendBounded ∧
      ∃ (I : PbTypeC GF) (O : PbOwned I) (W : Type) (toW : I.data.C → W) (w : T'.M → W),
        (∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ (hd : PbHold) (c : I.data.C), pbHeld I O hd l c) ∧
        ∀ (hd : PbHold) (l : Loc) (c : I.data.C) (m : T'.M), toW c = w m → I.data.marshals (I.data.modelOf c) →
          (∃ e, T'.enc = some e ∧ e m (pbEncC I c)) → I.data.size c ≤ n → pbHeld I O hd l c ⊢ T'.send l m := by
  obtain ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, hx, h1, h2, h3, h5, h6, hwo⟩ := h
  have hx1 : PbExactOk I O (fun _ => True) ∨ PbExactSeqOk I O (fun _ => True) := by
    rcases hx with hx | ⟨hx, -⟩ | ⟨hx, -⟩
    · exact .inl (hx.mono fun _ _ => trivial)
    · exact .inl hx
    · exact .inr hx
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
  refine ⟨T', ⟨W, wire, enc, I, O, toW, he, hg, hz, hc, ho, .inr (hx1.imp (fun h => ⟨h, hs⟩) (fun h => ⟨h, hs⟩)), ?_⟩, rfl, ?_, I, O, W, toW, wire, ?_, ?_⟩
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
