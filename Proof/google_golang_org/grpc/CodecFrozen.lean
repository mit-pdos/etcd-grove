/-
**The bridge of a reply model whose sender's message is the frozen object** (K-a2, 2026-12-28): etcd's replies are sent
frozen (`I.data.roC`), at a content `toM` reads as the model, with no bound of their own (`wireLen`'s default). For such a
model `CodecAtE` is one obligation, that the decoded message is the receiver's (`ProtoMsg.codecAtE_of_frozen`).
-/
module

public import Proof.google_golang_org.grpc.InvGrpcCodec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`CodecAtE` of a model sent frozen**: the wire's encodings are those of the contents meeting `okE`, which says that
the content marshals, that its unknown fields are well-formed, and `ok`, what a sender's content meets. -/
theorem ProtoMsg.codecAtE_of_frozen {T : ProtoMsg GF} {I : PbTypeC GF} {O : PbOwned I} {toM : I.data.C → T.M}
    (ok okE : I.data.C → Prop)
    (hty : I.data.ty = T.ty)
    (henc : ∀ c, okE c ↔ I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c ∧ ok c)
    (hsend : ∀ l m, T.send l m ⊣⊢ ∃ c : I.data.C, I.data.roC l c ∗ ⌜toM c = m ∧ ok c⌝)
    (hwl : ∀ m, grpcMsgMax ≤ T.wireLen m)
    (hbl : ∀ l, T.blank l ⊢ O.anyC l) (hown : ∀ l, T.own l ⊣⊢ O.anyC l)
    (hrecv : ∀ (l : Loc) (c : I.data.C), I.data.ufValid c → ok c →
      I.data.decC l c ⊢ |={⊤}=> T.recv l (toM c) ∗ T.recvOwn l (toM c)) :
    T.CodecAtE (wireEncRel toM okE (pbEncC I)) I O toM := by
  refine ⟨hty, ?_, ?_, hbl, hown, ?_⟩
  · intro m bs h
    obtain ⟨c, h1, h2, h4⟩ := h
    exact ⟨c, h1, ((henc c).1 h2).1, ((henc c).1 h2).2.1, h4⟩
  · intro l m
    iintro H
    ihave ⟨%c, Hc, %Hm⟩ := (hsend l m).1 $$ H
    have := I.data.roC_persistent l c
    icases Hc with #Hc
    ihave %Hu := I.data.roC_ufValid l c $$ Hc
    iexists PbHold.frozen, c
    simp only [pbHeld]
    isplitr
    · ipureintro
      exact ⟨Hm.1, fun hm => ⟨c, Hm.1, (henc c).2 ⟨hm, Hu, Hm.2⟩, rfl⟩,
        fun h => absurd h (Nat.not_lt.2 (hwl m))⟩
    isplitr
    · iexact Hc
    iintro -
    iapply (hsend l m).2
    iexists c
    isplitr
    · iexact Hc
    · ipureintro; exact Hm
  · intro l c hu huq he
    obtain ⟨c₀, -, h2', h5⟩ := he
    obtain ⟨h2, h3, h4⟩ := (henc c₀).1 h2'
    have e : c₀ = c := huq c₀ h2 h3 h5.symm
    exact hrecv l c hu (e ▸ h4)

end defs

end EtcdGrove
end Perennial
