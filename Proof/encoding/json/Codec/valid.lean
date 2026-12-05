/-
The proof of `valid` (`Spec/encoding/json/Codec/valid.lean`): the codec's `Scan` (`scanOk F`) gives
where the value ends, `n`; then `skipSpace` of `data[n:]` reaches its end exactly when every byte
after the value is whitespace (`leadSpace_eq_length`).
-/
module

public import Spec.encoding.json.Codec.valid
public import Spec.encoding.json.Codec.skipSpace
public import Proof.encoding.json.ValidLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace encoding.json

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.json.Assumptions]

theorem valid.wp_proof (wp_skipSpace : skipSpace.spec (GF := GF) (hG := hG)) :
    valid.spec (GF := GF) (hG := hG) := by
  intro F c data dq bs
  wp_start as ⟨#HS, #Hscan, Hs⟩
  unfold models_lab.jsoncodec.scanOk
  icases Hscan with ⟨%HF, #Hscan⟩
  wp_auto
  wp_apply Hscan $$ Hs
  iintro Hs
  wp_auto
  have hn := HF bs true
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  obtain ⟨hn0, hnl, hnn⟩ := valid_arith (F bs true).2 data.len bs.length hn Hlen.1 Hlen.2
  wp_if_destruct
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hn0, hnl, Hwf.2⟩)]
    ihave ⟨Hpre, Hrest⟩ := (ownSlice_split_all (F bs true).2 data dq bs ⟨hn0, hnl⟩).1 $$ Hs
    wp_apply wp_skipSpace $$ Hrest as Hrest
    rw [valid_eq F bs data.len (by simpa using Hif) hn Hlen.1 Hlen.2]
    iapply HΦ
    iapply (ownSlice_split_all (F bs true).2 data dq bs ⟨hn0, hnl⟩).2
    iframe
  · have hd : decide (models_lab.jsoncodec.jsonValid F bs) = false :=
      decide_eq_false (fun h => Hif h.1)
    rw [hd]
    iapply HΦ $$ Hs

end proof

end encoding.json
end Perennial
