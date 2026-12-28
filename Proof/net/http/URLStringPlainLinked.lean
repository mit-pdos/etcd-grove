/-
`URLStringPlain_spec` (`url.URL.String` of a plain URL), linked over net/url's proofs.
-/
module

public import Proof.net.http.URLStringPlain
public import Proof.net.url.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProgramLogic

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

theorem wp_URLStringPlain [_root_.Perennial.net.url.Assumptions] [_root_.Perennial.strings.Assumptions] :
    URLStringPlain_spec (GF := GF) (hG := hG) :=
  URLStringPlain.wp_proof _root_.Perennial.net.url.URL.String.wp

theorem wp_URLString [_root_.Perennial.net.url.Assumptions] [_root_.Perennial.strings.Assumptions] :
    URLString_spec (GF := GF) (hG := hG) :=
  URLString.wp_proof _root_.Perennial.net.url.URL.String.wp

end http
end EtcdGrove
end Perennial
