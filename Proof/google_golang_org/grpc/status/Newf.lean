/-
The proof of `Spec/google_golang_org/grpc/status/Newf.lean`, over grpc's translated `status`, the
spec of `status.New` and Perennial's `fmt.Sprintf`.
-/
module

public import Spec.google_golang_org.grpc.status.Newf
public import Spec.google_golang_org.grpc.status.New
public import Perennial.Proof.fmt

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [status_sem : google_golang_org.grpc.status.Assumptions]

/-- `status.Newf(c, format, args...)` (`status/status.go:53-55`): `New(c, fmt.Sprintf(format,
args...))`. -/
theorem status.Newf.wp_proof
    (wp_Sprintf : _root_.Perennial.fmt.Sprintf.spec (GF := GF) (hG := hG))
    (wp_New : status.New.spec (GF := GF) (hG := hG)) :
    status.Newf.spec (GF := GF) (hG := hG) := by
  intro c format ps args_sl xs args dq hf hfits
  wp_start as ⟨Hsl, Hargs⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_auto
  wp_apply (wp_Sprintf format ps args_sl xs args dq hf hfits) $$ [$Hsl $Hargs]
    as %r ⟨Hsl, Hargs, %hr⟩
  wp_apply (wp_New c r) as %s #Hs
  iapply HΦ
  iexists r
  iframe Hsl Hargs Hs
  ipureintro; exact hr

end proof

end EtcdGrove
end Perennial
