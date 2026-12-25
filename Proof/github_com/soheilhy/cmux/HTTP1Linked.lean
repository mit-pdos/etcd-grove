/-
`HTTP1` with its callees' proofs linked, over the real bodies of `bufio` and `net/http`. `bytes.IndexByte`, which Perennial
does not translate yet, is a hypothesis (`Spec/bytes/IndexByte.lean`).
-/
module

public import Proof.github_com.soheilhy.cmux.Link
public import Proof.github_com.soheilhy.cmux.HTTP1
public import Proof.bufio.ReadLineLinked
public import Proof.net.http.ParseHTTPVersionLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace cmux_links

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]

variable [π : NetProtoGS]

theorem cmux.wp_HTTP1 (h_IndexByte : bytes.IndexByte.spec (GF := GF) (hG := hG)) :
    cmux.HTTP1.spec (GF := GF) (hG := hG) :=
  cmux.HTTP1.wp_proof bufio.wp_NewReaderOk (bufio.Reader.wp_ReadLine h_IndexByte) cmux.wp_parseRequestLine
    http.wp_ParseHTTPVersion

end links

end cmux_links
end EtcdGrove
end Perennial
