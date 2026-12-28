/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelText.lean`: a fresh encoder, the fields, its string.
-/
module

public import Net.Proof.models_lab.pbtext.AnySpecs
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelText
public import Net.Spec.models_lab.pbtext.NewEncoder
public import Net.Spec.models_lab.pbtext.Encoder__String
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelTextFields
public import Proof.go_etcd_io.raft.v3.PbSnapEnc

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfState.PbModelText.wp_proof
    (wp_NewEncoder : models_lab.pbtext.NewEncoder.spec (GF := GF) (hG := hG))
    (wp_String : models_lab.pbtext.Encoder.String.spec (GF := GF) (hG := hG))
    (wp_PbModelTextFields : raftpb.ConfState.PbModelTextFields.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelText.spec (GF := GF) (hG := hG) := by
  intro p dq o
  wp_start as Hcs
  rcases o with _ | c
  · simp only [csOptCC]
    icases Hcs with %Hp
    subst Hp
    wp_auto
    iapply HΦ
    ipureintro; rfl
  · simp only [csOptCC]
    icases Hcs with (Hcs | Hcs)
    all_goals
      ihave %Hp := csPtsCC_ne_null _ _ _ _ $$ Hcs
      wp_auto
      simp only [decide_eq_false Hp]
      wp_auto
      wp_apply wp_NewEncoder as %e He
      ihave He := models_lab.pbtext.ownEncoder_intro e 0 $$ He
      try wp_auto
      wp_apply wp_PbModelTextFields $$ [$Hcs $He] as ⟨Hcs, He⟩
      try wp_auto
      wp_apply (models_lab.pbtext.Encoder.String.any wp_String) $$ [$He] as %s -
      try wp_auto
      iapply HΦ
      first
        | (ileft; iexact Hcs)
        | (iright; iexact Hcs)

end proof

end EtcdGrove
end Perennial
