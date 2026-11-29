/- Lean-first (no Rocq counterpart).

`AcceptAll.wp_proof`: the model's three closures, each a constant.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.AcceptAll

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine (initSpec stepSpec equalSpec isEqHash stepPost)
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

theorem AcceptAll.wp_proof : AcceptAll.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_func_lits
  wp_auto
  iapply HΦ
  unfold isEqHash
  simp only
  isplitr
  · ipureintro; trivial
  isplitr
  · -- Init
    unfold initSpec
    iintro !> %Φ' _ HΦ'
    wp_auto
    iapply HΦ'
    unfold acceptS; simp only; iempintro
  isplitr
  · ipureintro; exact ⟨trivial, nofun⟩
  isplitr
  · -- Step
    unfold stepSpec
    iintro %k %v %S %i %o
    iintro !> %Φ' _ HΦ'
    wp_auto
    iapply HΦ'
    unfold stepPost acceptS acceptM
    simp only [Option.isSome_some]
    iframe
    ipureintro; trivial
  isplitr
  · ipureintro; nofun
  isplitr
  · -- Equal
    unfold equalSpec
    iintro %ka %kb %v %w %sa %sb
    iintro !> %Φ' _ HΦ'
    wp_auto
    iapply HΦ'
    unfold acceptS; simp only
    iframe
    ipureintro; exact ⟨trivial, trivial, fun _ => trivial⟩
  ileft; ipureintro; trivial

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
