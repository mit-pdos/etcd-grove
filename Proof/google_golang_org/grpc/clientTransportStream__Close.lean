/-
The proof of `grpc.clientTransportStream.Close`
(`Spec/google_golang_org/grpc/clientTransportStream__Close.lean`): `status.Convert`'s status, then
`closeStream`'s spec at the nil metadata (no rows: the trailer unchanged, `cliMdOk_nil`), the cancel
exactly when `err` is not `nil`.
-/
module

public import Spec.google_golang_org.grpc.clientTransportStream__Close
public import Spec.google_golang_org.grpc.clientTransportStream__closeStream
public import Spec.google_golang_org.grpc.status.Convert

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS] [σs : NetSlotGS]
variable [package_sem : google_golang_org.grpc.Assumptions]

theorem grpc.clientTransportStream.Close.wp_proof
    (wp_Convert : status.Convert.spec (GF := GF) (hG := hG))
    (wp_closeStream : grpc.clientTransportStream.closeStream.spec (GF := GF) (hG := hG)) :
    grpc.clientTransportStream.Close.spec (GF := GF) (hG := hG) := by
  intro s cs Svc Pc fs κ ent γ E I err m c
  wp_start as ⟨#Hs, #Hrst, #Hok, #Hdesc, #Hcode, HU⟩
  ihave #Hst : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.status $$ []
  · iPkgInit
  (try wp_auto)
  ihave #Hmd := cliMdOk_nil (GF := GF)
  cases err with
  | nil =>
    (try wp_auto)
    wp_apply wp_Convert GoInterface.nil m c $$ [] as %st #Hcv
    · iframe #
    (try wp_auto)
    wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I GoInterface.nil false st map.nil ∅ $$ [HU]
    · iframe #
      isplitr
      · ileft; ipureintro; rfl
      iintro %σ %hσ HE -
      rw [GMap.map_size_empty]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      iapply HU $$ %σ %st %hσ [] HE
      iunfold convStatusIs; iexact Hcv
    (try wp_auto)
    iapply HΦ; itrivial
  | ok ei =>
    icases Hrst with (%hn | #Hrst)
    · cases hn
    (try wp_auto)
    wp_apply wp_Convert (GoInterface.ok ei) m c $$ [] as %st #Hcv
    · iframe #
    (try wp_auto)
    wp_apply wp_closeStream s cs Svc Pc fs κ ent γ E I (GoInterface.ok ei) true st map.nil ∅ $$ [HU]
    · iframe #
      iintro %σ %hσ HE -
      rw [GMap.map_size_empty]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      iapply HU $$ %σ %st %hσ [] HE
      iunfold convStatusIs; iexact Hcv
    (try wp_auto)
    iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
