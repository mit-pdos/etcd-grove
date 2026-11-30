/-
Lean-first (no Rocq counterpart). #68 H1 P1 (2026-11-29): the proof of `State.name`.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__name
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

theorem State.name.wp_proof : State.name.spec (GF := GF) (hG := hG) := by
  intro p s k
  wp_start as ⟨#Hs, %Hk⟩
  iunfold stateRO at Hs
  iNamed Hs
  iNamed Hf
  iStructNamed Hp
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hc, #Hsrv, %Hb⟩
  iStructNamed Hc
  ihave Hat := strsRO_at gc.Server' s.cfg.server k Hk $$ Hsrv
  wp_auto
  wp_apply wp_load_at _ _ _ Hk.1 $$ [Hat]
  · iexact Hat
  try iintro -
  wp_auto
  unfold State.name
  iapply HΦ
  ipureintro; trivial

end proof

end HraftCheck
end EtcdGrove
end Perennial
