/-
Consistency checks for the three remaining probe-worker method contracts.
Build the two review modules as described in README.md.
-/
import ProbeCheck
import TimeWitness
import Proof.net.http.WitCli
import Proof.net.http.WitTransport

noncomputable section
namespace Perennial.EtcdGrove.probing
open Iris Iris.BI Iris.ProofMode
open scoped Perennial.EtcdGrove.http

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- In the shared interpretation the escaped path for this literal is the
path itself. Use the existing constructor witness at precisely that URL.
The interpretation hides all context details. -/
theorem literalImpl_witness [net.http.Assumptions] :
    literalImpl http.newRequestModel (httpPredsInterp : http.HttpPreds GF) := by
  intro host u hh hu
  have he : u = http.urlOf.interp host go!"/raft/probing" := by
    rw [http.urlOf.interp_plain _ _ hh rfl, hu]
    rfl
  have hm := http.NewRequest_implOk_witness (GF := GF) (hG := hG)
    (go!"GET") u GoInterface.nil (.fixed []) host (go!"/raft/probing")
    (Or.inl he) hh rfl (Or.inr rfl)
  iintro %Φ !> Hbody HΦ
  wp_apply hm $$ [$Hbody] as %r ⟨Hreq, Hstream⟩
  iapply HΦ
  isplitl [Hreq]
  · unfold http.getReq; iexact Hreq
  isplitl [Hstream]
  · iexact Hstream
  dsimp only [http.reqCtxP, http.reqCtxRaw.interp]
  imodintro
  itrivial

/-- The shared transport witness always fails the dial. Neither the
successful reader nor an upgraded connection is observed in this model. -/
theorem tripImpl_witness [context.Assumptions] (reads closes : Bodies) (upgrade : val) :
    tripImpl http.rtModel (httpPredsInterp : http.HttpPreds GF) reads closes upgrade := by
  intro tr r host P _ _
  iintro %Φ !> - HΦ
  unfold http.rtModel http.failedRespV
  wp_auto
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact http.deErr_ne_nil
  iapply http.errStrOk_deErr

/-- The timestamp body contract gives exactly the premise of decodeNow,
provided the method table pins that body. -/
theorem timeSpec_of_impl (impl : val)
    [MethodUnfold (go.GoType.PointerType time.Time.ty) go!"UnmarshalText" impl]
    (h : time.Time.UnmarshalText.implSpecZero (GF := GF) (hG := hG) impl) :
    timeSpec (GF := GF) (hG := hG) :=
  timeUnmarshal_of_impl impl h

#print axioms literalImpl_witness
#print axioms tripImpl_witness
#print axioms timeSpec_of_impl
end Perennial.EtcdGrove.probing
