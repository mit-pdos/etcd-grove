/-
`http.ParseHTTPVersion` with its callees' proofs linked.
-/
module

public import Proof.net.http.ParseHTTPVersion
public import Perennial.Proof.strings.Link
public import Perennial.Proof.strconv.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]


theorem http.wp_ParseHTTPVersion : http.ParseHTTPVersion.spec (GF := GF) (hG := hG) :=
  http.ParseHTTPVersion.wp_proof strings.wp_HasPrefix strconv.wp_ParseUint

end links

end EtcdGrove
end Perennial
