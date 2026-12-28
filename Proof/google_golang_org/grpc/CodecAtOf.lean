/-
**`CodecAtE` of a model whose sender owns the message** (K-a2, 2026-12-28; a theorem, no trusted text): the clauses a type
has left to prove, when its encodings are those of the contents meeting `ok` and its receiver needs no more than `ok`.
-/
module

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

/-- **`CodecAtE` from an owning sender**: it holds an owned content read as `m`, meeting `ok` if it marshals, below the
model's `wireLen`, and gets it back; a decoded content meeting `ok` is the receiver's. -/
theorem ProtoMsg.codecAtE_of {T : ProtoMsg GF} {I : PbTypeC GF} {O : PbOwned I} {ok : I.data.C → Prop}
    {toM : I.data.C → T.M} (hty : I.data.ty = T.ty)
    (hok : ∀ c, ok c → I.data.marshals (I.data.modelOf c) ∧ I.data.ufValid c)
    (hsend : ∀ (l : Loc) (m : T.M), T.send l m ⊢ ∃ c : I.data.C, O.ownC l c ∗
      ⌜toM c = m ∧ (I.data.marshals (I.data.modelOf c) → ok c) ∧ I.data.size c ≤ T.wireLen m⌝ ∗
      (O.ownC l c -∗ T.send l m))
    (hblank : ∀ l, T.blank l ⊢ O.anyC l) (hown : ∀ l, T.own l ⊣⊢ O.anyC l)
    (hrecv : ∀ (l : Loc) (c : I.data.C), ok c →
      I.data.decC l c ⊢ |={⊤}=> T.recv l (toM c) ∗ T.recvOwn l (toM c)) :
    T.CodecAtE (wireEncRel toM ok (pbEncC I)) I O toM := by
  refine ⟨hty, ?_, ?_, hblank, hown, ?_⟩
  · rintro m bs ⟨c, hm, hc, hb⟩
    exact ⟨c, hm, (hok c hc).1, (hok c hc).2, hb⟩
  · intro l m
    iintro H
    ihave ⟨%c, Hc, %hp, Hw⟩ := (hsend l m) $$ H
    iexists PbHold.own, c
    isplitr
    · ipureintro; exact ⟨hp.1, fun hm => ⟨c, hp.1, hp.2.1 hm, rfl⟩, fun _ => hp.2.2⟩
    simp only [pbHeld]
    isplitl [Hc]
    · iexact Hc
    · iexact Hw
  · rintro l c - huq ⟨c', -, hc', hb⟩
    obtain rfl : c' = c := huq c' (hok c' hc').1 (hok c' hc').2 hb.symm
    exact hrecv l c' hc'

end codec

end EtcdGrove
end Perennial
