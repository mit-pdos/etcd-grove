module

public import Proof.encoding.hex.Encode
public import Proof.encoding.hex.EncodedLen
public import Proof.encoding.hex.EncodeToString

@[expose] public section

namespace Perennial.EtcdGrove.hex
open Iris Perennial.encoding.hex
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : encoding.hex.Assumptions]

theorem wp_EncodeToString : EncodeToString.spec (GF := GF) :=
  EncodeToString.wp_proof EncodedLen.wp_proof Encode.wp_proof

end Perennial.EtcdGrove.hex
