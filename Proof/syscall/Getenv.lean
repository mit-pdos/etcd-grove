/-
Proof of `Spec/syscall/Getenv.lean`, over the Go model (`models/syscall/model.go`): `envGet`, then
`gomodel.Choose` when the value is `""`.
-/
module

public import Spec.syscall.Getenv
public import Spec.syscall.envGet
public import Perennial.Spec.internal.gomodel.Choose
-- (for the linking modules, which pass `internal.gomodel.wp_Choose`)
public import Perennial.Proof.internal.gomodel.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.syscall.Assumptions]

theorem syscall.Getenv.wp_proof
    (wp_envGet : syscall.envGet.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG)) :
    syscall.Getenv.spec (GF := GF) (hG := hG) := by
  intro _S _ok _hX key
  wp_start
  wp_auto
  wp_apply wp_envGet
  wp_if_destruct
  · wp_apply wp_Choose as %b -
    rw [← Hif]
    iapply HΦ
    ipureintro
    intro h; exact absurd rfl h
  · iapply HΦ
    ipureintro
    intro _; rfl

end proof

end EtcdGrove
end Perennial
