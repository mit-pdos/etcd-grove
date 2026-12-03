/-
The proof of `QuePaxa/Spec/raxos/proto/client/ClientBatch__PbModelUnmarshal.lean`: the batch reset to
`ClientBatch{}` (an empty one, `cbEmpty`), decoded into at depth 10000 (`PbModelDecode`), and, decoded, owned
whole (`cbDecSt_own`, its levels valid: `cbDecodeC_ufOk`).
-/
module

public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelUnmarshal
public import QuePaxa.Spec.raxos.proto.client.ClientBatch__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Perennial.raxos.msg Perennial.EtcdGrove

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : raxos.proto.client.Assumptions]

set_option goose.wp.extras true

open Iris.ProofMode in
/-- An empty batch being decoded into, from its zero struct. -/
theorem cbDecSt_empty (l : Loc) (v : raxos.proto.client.ClientBatch) (h1 : v.Sender' = 0) (h2 : v.Id' = [])
    (h3 : v.Messages' = slice.nil) (h4 : v.unknownFields' = slice.nil)
    (h5 : stateOk (clientMI 0) v.state') :
    (l ↦ v : IProp GF) ⊢ cbDecSt l cbEmpty := by
  iintro Hl
  unfold cbDecSt cbEmpty
  iexists v, []
  iframe Hl
  rw [h3, h4]
  isplitr
  · ipureintro; exact ⟨h1, h2, h5⟩
  isplitr
  · iapply ownSlice_nil
  isplitr
  · iapply ownSliceCap_nil
  isplitr
  · simp only [cbEmpty]; iapply BigSepL2.bigSepL2_nil.2; iempintro
  isplitr
  · iapply ownSlice_nil
  · iapply ownSliceCap_nil

theorem raxos.proto.client.ClientBatch.PbModelUnmarshal.wp_proof
    (wp_Decode : raxos.proto.client.ClientBatch.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raxos.proto.client.ClientBatch.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := cbDecSt_empty (GF := GF) l _ rfl rfl rfl rfl (stateOk_zero _) $$ Hl
  wp_apply (wp_Decode l cbEmpty b dq bs (W64 10000) (by decide)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  cases hd : cbDecodeInto cbEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    (try wp_auto)
    iapply HΦ
    rw [show cbDecodeC bs = none from hd]
    simp only
    iframe Hb
    ipureintro
    intro h; cases h
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : c'.ufOk := cbDecodeC_ufOk hd
    wp_auto
    iapply HΦ
    rw [show cbDecodeC bs = some c' from hd]
    simp only
    iframe Hb
    isplitr
    · ipureintro; first | rfl | trivial
    iapply cbDecSt_own l c' huf $$ Hst

end proof

end Perennial
