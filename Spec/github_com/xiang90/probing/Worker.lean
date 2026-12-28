/-
Network operations of one tick. The worker does not inspect the request
after RoundTrip and closes the response on either path. Only the decoding
path needs to read a fresh body.
-/
module

public import Spec.github_com.xiang90.probing.AddHTTP

@[expose] public section
noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

abbrev probing.getProbe.spec : Prop :=
  ∀ (s : GoString), types.plainPeerURL s →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
      (App (App (App (Val (@! _root_.Perennial.net.http.NewRequest))
        (Val #(go!"GET"))) (Val #(s ++ go!"/raft/probing"))) (Val #GoInterface.nil))
    {{ (r : Loc), RET (PairV #r #GoInterface.nil);
        http.reqOwn r (http.getReq (s.drop 7) go!"/raft/probing") ∗ http.reqStream r (.fixed []) ∗
        http.reqCtx r _root_.Perennial.context.backgroundCtxVal }}

/-- A 101 response can carry a readWriteCloserBody, outside the registered
protocol’s regular HTTP reader types. Only a 200 needs a fresh reader.
The non-200 arm gives a Close triple together with one copy of its precondition. -/
def probing.probeBody (fresh : GoInterface → IProp GF) (code : w64) (rd : GoInterfaceOk) : IProp GF :=
  if code = W64 200 then iprop(http.respCloser (.ok rd) ∗ fresh (.ok rd))
  else iprop(∃ P : IProp GF, P ∗ {{ P }} (App (Val #(methods rd.ty go!"Close" rd.v)) (Val #()))
    {{ (e : GoInterface), RET #e; True }})

abbrev probing.tripProbe.spec (fresh : GoInterface → IProp GF) : Prop :=
  ∀ (s : GoString) (tr : GoInterfaceOk) (r : Loc) (P : http.Proto GF), types.plainPeerURL s →
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.rtProbeOk (.ok tr) ∗
       http.httpProtoAt (s.drop 7) P ∗
       http.reqOwn r (http.getReq (s.drop 7) go!"/raft/probing") ∗ http.reqStream r (.fixed []) ∗
        http.reqCtx r _root_.Perennial.context.backgroundCtxVal }}
      (App (Val #(methods tr.ty go!"RoundTrip" tr.v)) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
       (⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err) ∨
       ⌜err = GoInterface.nil⌝ ∗ ∃ (code : w64) (msg : GoString) (rd : GoInterfaceOk),
         http.respF go!"StatusCode" resp ↦□ code ∗ http.respF go!"Status" resp ↦□ msg ∗
         http.respF go!"Body" resp ↦□ GoInterface.ok rd ∗
         probing.probeBody fresh code rd }}

abbrev probing.newProbeDecoder.spec (fresh : GoInterface → IProp GF)
    (decoder : Loc → IProp GF) : Prop :=
  ∀ (rd : GoInterfaceOk),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ fresh (.ok rd) }}
      (App (Val (@! encoding.json.NewDecoder)) (Val #(GoInterface.ok rd)))
    {{ (d : Loc), RET #d; decoder d }}

abbrev probing.decodeProbe.spec (decoder : Loc → IProp GF) : Prop :=
  ∀ (d hh : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ encoding.json.codecDirect ∗ decoder d ∗
       hh ↦ zero_val github_com.xiang90.probing.Health }}
      (App (Val (d @!! go.GoType.PointerType encoding.json.Decoder.ty @!! go!"Decode"))
        (Val #(interface.mkOk (go.GoType.PointerType github_com.xiang90.probing.Health.ty) #hh)))
    {{ (err : GoInterface), RET #err; http.errStrOk err ∗ ∃ h : github_com.xiang90.probing.Health, hh ↦ h }}

end spec

end EtcdGrove
end Perennial
