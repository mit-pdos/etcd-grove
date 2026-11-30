/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.IsQuorum`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__IsQuorum
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StateLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.EvalLaws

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

theorem State.IsQuorum.wp_proof : State.IsQuorum.spec (GF := GF) (hG := hG) := by
  intro p s sl xs
  wp_start as ⟨#Hs, #Hx, %Hl⟩
  iunfold stateRO at Hs
  iNamed Hs
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hc, #Hsrv, %Hb⟩
  iStructNamed Hc
  ihave %Hxl := strsRO_len sl xs $$ Hx
  ihave %Hsl := strsRO_len gc.Server' s.cfg.server $$ Hsrv
  wp_auto
  have hm : sint.Z (sl.len * W64 2) = sint.Z sl.len * 2 := by
    have : 0 ≤ sint.Z sl.len := by rw [Hxl]; omega
    word
  have hv : decide (sint.Z gc.Server'.len < sint.Z (sl.len * W64 2)) = s.isQuorum xs := by
    unfold State.isQuorum
    rw [hm, Hxl, Hsl]
    simp only [decide_eq_decide]
    omega
  rw [hv]
  iapply HΦ
  ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
