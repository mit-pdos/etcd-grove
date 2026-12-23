/- The probe handler only needs time.Time.MarshalJSON at a timestamp whose location is time.Local. -/
module

public import Proof.github_com.xiang90.probing.NewHandler
public import Proof.github_com.xiang90.probing.HealthEnc
public import Net.Proof.models_lab.jsoncodec.Linked
public import Proof.time.NowLoc
public import Proof.time.Time__MarshalJSON
public import Perennial.Proof.time.Link
public import Proof.encoding.json.Results
public import Proof.encoding.json.Codec.NewEncoder
public import Proof.encoding.json.Codec.Encoder__Encode_resp
public import Proof.net.http.AxiomsCore

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI
open models_lab.jsoncodec
section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.xiang90.probing.Assumptions]

theorem probing.NewHandler.wp_linked
    (hTime : probing.timeMarshalSpec (GF := GF) (hG := hG)) :
    probing.NewHandler.spec (GF := GF) (hG := hG) := by
  letI : _root_.Perennial.encoding.json.EncoderRep GF :=
    _root_.Perennial.encoding.json.encRepModel (hG := hG)
  exact probing.NewHandler.wp_proof
    (time.Now.wp_proofLoc _root_.Perennial.time.wp_runtimeNow)
    _root_.Perennial.encoding.json.NewEncoder.wp_proof
    (_root_.Perennial.encoding.json.Encoder.Encode_resp.wp_proofReady
      _root_.Perennial.encoding.json.marshalAny.wp http.respWrite_ok)
    (probing.Health.JSONModelMarshal.wp_proof
      ⟨Valid.wp, Nesting.wp, AppendCompact.wp, AppendRaw.wp, AppendBool.wp⟩ hTime)

theorem probing.NewHandler.wp_of_time (impl : val)
    [MethodUnfold time.Time.ty go!"MarshalJSON" impl]
    (h : time.Time.MarshalJSON.implSpecLocal (GF := GF) (hG := hG) impl) :
    probing.NewHandler.spec (GF := GF) (hG := hG) := by
  apply probing.NewHandler.wp_linked
  intro t l ht
  wp_start as #Hl
  wp_apply (h t l ht) $$ [$Hl] as %x %e Hret
  iapply HΦ; iexact Hret

end link
end Perennial.EtcdGrove
