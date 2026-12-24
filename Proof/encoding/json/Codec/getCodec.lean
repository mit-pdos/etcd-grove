/-
Proofs of `getCodec` and `decoderCodec` (`Spec/encoding/json/Codec/getCodec.lean`): under `codecMu`, the invariant's
half of `codec` agrees with the registered codec kept for good; it is not `nil`, so no panic (as
net/rpc's `getCodec`).
-/
module

public import Spec.encoding.json.Codec.getCodec
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

-- Both lookups read the same registry cell under the same lock.
-- With a registration the fallback in decoderCodec is unreachable.
local macro "read_registered_codec" lk:ident ulk:ident post:pmTerm : tactic => `(tactic| (
  wp_start as #Hset
  unfold codecSetWith
  icases Hset with ⟨#Hsync, #Hmu, %c, %Hcnn, #Hcodec, #Hc⟩
  wp_auto
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply $lk:ident γHmu (globalAddr encoding.json.codecMu) codecInv $$ [Hsync Hmu] as ⟨Hown, Hinv⟩
  · iframe Hmu
  unfold codecInv
  icases Hinv with ⟨%c', Hhalf⟩
  icombine Hhalf Hcodec gives %Heq
  subst Heq
  wp_apply $ulk:ident γHmu (globalAddr encoding.json.codecMu)
      iprop(∃ c : Loc, typedPointsto (globalAddr encoding.json.codec) c (DFrac.own (1 : Qp).half))
      $$ [Hsync Hmu Hown Hhalf]
  · iframe Hmu Hown
    iexists c'; iexact Hhalf
  rw [decide_eq_false Hcnn]
  wp_auto
  iapply $post
  iexact Hc))

theorem getCodec.wp_proof (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    getCodec.spec (GF := GF) (hG := hG) := by
  intro fm fu
  read_registered_codec wp_Lock wp_Unlock HΦ

theorem decoderCodec.wp_proof (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    decoderCodec.spec (GF := GF) (hG := hG) := by
  intro fm fu v
  read_registered_codec wp_Lock wp_Unlock HΦ

end proof

end encoding.json
end Perennial
