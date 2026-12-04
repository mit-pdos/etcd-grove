/-
The proof of `Spec/google_golang_org/grpc/status/NewfNoDetails.lean`: `New(c, fmt.Sprintf(format,
args...))` (`status/status.go:53-55`), over `fmt.Sprintf` and `status.NewNoDetails.spec`.
-/
module

public import Spec.google_golang_org.grpc.status.NewfNoDetails
public import Spec.google_golang_org.grpc.status.NewNoDetails
public import Perennial.Proof.fmt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]

theorem status.NewfNoDetails.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_New : status.NewNoDetails.spec (GF := GF) (hG := hG)) :
    status.NewfNoDetails.spec (GF := GF) (hG := hG) := by
  intro c format ps args_sl xs args dq hf hfits
  wp_start as ⟨Hsl, Hargs⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Sprintf format ps args_sl xs args dq hf hfits) $$ [$Hsl $Hargs]
    as %r ⟨Hsl, Hargs, %hr⟩
  wp_apply (wp_New c r) as %s ⟨#Hs, #Hnd⟩
  iapply HΦ
  iexists r
  iframe Hsl Hargs Hs Hnd
  ipureintro; exact hr

end proof

end EtcdGrove
end Perennial
