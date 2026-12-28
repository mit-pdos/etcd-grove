/-
**A third kept negative test of `ProtoMsg.CodecOk` and `StreamMsg.CodecOk`: a type with hand-written `PbModel*` methods**
(2026-12-28; #102 8150113452, condition F1). The proofs of a model's codec contract are over its Go type's `PbModel*`
methods, which are protobuf-go's codec only where `models/protobuf/pbgen.py` generates them. Until this date a script looked
for the ways a proof could use the class at another type, and missed four: `by right; exact h`, `by simp [grpcRepOk, h]`, a
helper lemma restating the class's body, and an instance named as a generated one. The class now asks for a generated type
(`pbgenTys`), so there is nothing to look for: at any other type, `CodecOk` is false, however it is proved or restated.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace axiomcx.grpccodecok

open Iris Iris.BI

section hand
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **No model of a type pbgen does not generate is `CodecOk`.** -/
theorem not_codecOk {T : ProtoMsg GF} (h : T.ty ∉ pbgenTys) : ¬ T.CodecOk := by
  rintro ⟨_, _, _, _, _, _, -, hg, -⟩
  exact h hg

/-- **No stream model of a type pbgen does not generate is `CodecOk`.** -/
theorem s_not_codecOk {T : StreamMsg GF} (h : T.ty ∉ pbgenTys) : ¬ T.CodecOk := by
  rintro ⟨_, _, _, _, _, _, -, hg, -⟩
  exact h hg

/-- A message type with hand-written methods. -/
def handTy : go.GoType := .Named go!"example.com/hand.PutRequest" []

/-- Whether a type's name starts as `handTy`'s does. -/
def handHead : go.GoType → Bool
  | .Named n _ => n.head? == (go!"e" : GoString).head?
  | _ => false

set_option maxRecDepth 10000 in
theorem handTy_not_mem : handTy ∉ pbgenTys := by
  intro h
  have ha : (pbgenTys.all fun t => !handHead t) = true := by decide
  exact absurd (List.all_eq_true.mp ha handTy h) (by decide)

/-- **grpc may use a model of the hand-written type only as the registered one.** -/
theorem hand_reqOk {T : ProtoMsgT GF} (ht : T.ty = handTy) (h : grpcReqOk T) :
    T.enc = none ∧ grpcReqModelOf GF T.ty = some T :=
  h.resolve_right (not_codecOk (by rw [ht]; exact handTy_not_mem))

end hand

#print axioms handTy_not_mem
#print axioms hand_reqOk

end axiomcx.grpccodecok
end EtcdGrove
end Perennial
