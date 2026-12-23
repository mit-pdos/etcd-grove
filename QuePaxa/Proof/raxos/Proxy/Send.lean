/-
Package `proxy`: sending answers (`sendMessage`, `sendClientResponse`).
-/
module

public import QuePaxa.Proof.raxos.Proxy.Defs

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]

theorem Proxy.sendMessage.wp_proof (γ : QNames) (pr och : Loc) (γo : ChanNames) (peer : w64)
    (rp : raxos.common.RPCPair) (l : Loc) (c : Nat) (x r : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        pr.[Proxy, go!"outgoingMessageChan"] ↦□ och ∗ isChanBag γo och (outP γ) ∗
        ⌜rp.Code' = W8 1 ∧ rp.Obj' = interface.mkOk (go.GoType.PointerType raxos.proto.client.ClientBatch.ty) #l ∧
          c < nC ∧ sint.Z peer = clientName c⌝ ∗
        ⌜batchOk ⟨x, clientName c, [r]⟩ ∧ (encBatch ⟨x, clientName c, [r]⟩).length < 2 ^ 48⌝ ∗
        cbRoC l (cbOfBatch ⟨x, clientName c, [r]⟩) ∗ opAns γ x r }}
      (App (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"sendMessage")) (Val #peer)) (Val #rp))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hoch, #Hbag, %Hrp, %Hok, #Hrep, #Hans⟩
  wp_auto
  ipersist rpcPair
  wp_apply wp_bag_send $$ [Hbag]
  · iframe Hbag
    iunfold outP
    iexists rp, l, c, x, r
    dsimp only
    iframe rpcPair Hrep Hans
    isplitr
    · ipureintro; exact Hrp
    · ipureintro; exact Hok
  wp_end

/-- An executed batch's result `o` at `l`, as `sendClientResponse` needs it: the `"nil"` batch's
(sender `-1`, not sent) or an answer to client `c`'s request, frozen at `l`, well formed and short
(it marshals, item 7). -/
def ansP (γ : QNames) (l : Loc) (o : raxos.proto.client.ClientBatch) : IProp GF :=
  iprop(⌜sint.Z o.Sender' = -1⌝ ∨
    ∃ c x r, cbRoC l (cbOfBatch ⟨x, clientName c, [r]⟩) ∗ opAns γ x r ∗
      ⌜c < nC ∧ sint.Z o.Sender' = clientName c ∧ batchOk ⟨x, clientName c, [r]⟩ ∧
        (encBatch ⟨x, clientName c, [r]⟩).length < 2 ^ 48⌝)

instance ansP_persistent (γ : QNames) (l : Loc) (o : raxos.proto.client.ClientBatch) :
    Persistent (ansP (GF := GF) γ l o) := by
  unfold ansP; infer_instance

theorem Proxy.sendClientResponse.wp_proof (γ : QNames) (pr och : Loc) (γo : ChanNames) (rs : GoSlice)
    (outs : List raxos.proto.client.ClientBatch) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ∗
        pr.[Proxy, go!"outgoingMessageChan"] ↦□ och ∗ isChanBag γo och (outP γ) ∗
        pr.[Proxy, go!"clientBatchRpc"] ↦□ W8 1 ∗
        ⌜outs.length = sint.nat rs.len ∧ 0 ≤ sint.Z rs.len⌝ ∗
        ([∗list] k ↦ o ∈ outs,
          (sliceIndexRef raxos.proto.client.ClientBatch (k : Int) rs).[raxos.proto.client.ClientBatch, go!"Sender"]
            ↦□ o.Sender') ∗
        [∗list] k ↦ o ∈ outs, ansP γ (sliceIndexRef raxos.proto.client.ClientBatch (k : Int) rs) o }}
      (App (Val (pr @!! go.GoType.PointerType Proxy.ty @!! go!"sendClientResponse")) (Val #rs))
    {{ RET #(); True }} := by
  wp_start as ⟨#Hoch, #Hbag, #Hcode, %Hrslen, #Hrs, #Hans⟩
  wp_auto
  ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z rs.len⌝ : IProp GF)
      $$ [i]
  · iexists W64 0; iframe; ipureintro; exact ⟨by word, by word⟩
  wp_for HI
  wp_if_destruct
  · have Hilt : sint.nat i < outs.length := by word
    list_elem outs (sint.nat i) as o
    have Hb : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z rs.len := ⟨Hi.1, Hif⟩
    ihave #Hel : (sliceIndexRef raxos.proto.client.ClientBatch (sint.Z i) rs).[raxos.proto.client.ClientBatch,
        go!"Sender"] ↦□ o.Sender' $$ [Hrs]
    · rw [show sint.Z i = ((sint.nat i : Nat) : Int) by word]
      iapply (BigSepL.bigSepL_lookup (Φ := fun k y =>
        iprop((sliceIndexRef raxos.proto.client.ClientBatch (k : Int) rs).[raxos.proto.client.ClientBatch,
          go!"Sender"] ↦□ y.Sender'))
        Ho_lookup) $$ Hrs
    ihave #Ho : ansP (GF := GF) γ (sliceIndexRef raxos.proto.client.ClientBatch (sint.Z i) rs) o $$ [Hans]
    · rw [show sint.Z i = ((sint.nat i : Nat) : Int) by word]
      iapply (BigSepL.bigSepL_lookup (Φ := fun k y =>
        ansP (GF := GF) γ (sliceIndexRef raxos.proto.client.ClientBatch (k : Int) rs) y) Ho_lookup) $$ Hans
    repeat' (first | wp_auto | simp only [Hb, _root_.and_self, ↓reduceIte])
    wp_if_destruct
    · wp_for_post
      iframe
      iexists i + W64 1; iframe; ipureintro; exact ⟨by word, by word⟩
    · iunfold ansP at Ho
      icases Ho with (%Hm1 | ⟨%cl, %x, %r, #Hov, #Hop, %Hok⟩)
      · exfalso; apply Hif; word
      repeat' (first | wp_auto | simp only [Hb, _root_.and_self, ↓reduceIte])
      wp_apply Proxy.sendMessage.wp_proof γ pr och γo _ _ (sliceIndexRef raxos.proto.client.ClientBatch (sint.Z i) rs) cl x r
        $$ [Hbag Hoch Hov Hop]
      · iframe Hbag Hoch Hop Hov
        isplitr
        · ipureintro; exact ⟨rfl, rfl, Hok.1, Hok.2.1⟩
        · ipureintro; exact Hok.2.2
      wp_for_post
      iframe
      iexists i + W64 1; iframe; ipureintro; exact ⟨by word, by word⟩
  · wp_end

end proofs
end Perennial.raxos
