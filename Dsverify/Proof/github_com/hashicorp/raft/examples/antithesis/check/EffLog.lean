/-
Lean-first (no Rocq counterpart). #68 H1 P2 (2026-11-29): the proof of `EffLog`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EffLog
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.BindLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

set_option goose.wp.extras false in
theorem EffLog.wp_proof : EffLog.spec (GF := GF) (hG := hG) := by
  intro ll l snl sn b
  wp_start as ⟨#Hl, #Hsn⟩
  ihave %Hll := logRO_len ll l $$ Hl
  ihave %Hsl := logRO_len snl sn $$ Hsn
  wpx
  wp_if_destruct
  · wpx
    wp_if_destruct
    · wpx
      iapply HΦ
      unfold effLog
      rw [if_pos (by omega)]
      iexact Hsn
    · wpx
      iapply HΦ
      unfold effLog
      rw [if_neg (by omega)]
      iexact Hl
  · wpx
    iapply HΦ
    unfold effLog
    rw [if_neg (by omega)]
    iexact Hl

end proof

end HraftCheck
end EtcdGrove
end Perennial
