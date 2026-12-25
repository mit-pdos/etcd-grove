/-
`bufio.NewReader` and `(*Reader).ReadLine` over an `io.Reader` by Perennial's contract, with their callees' proofs linked.
-/
module

public import Perennial.Proof.bytes.Link
public import Proof.bufio.NewReaderOk
public import Proof.bufio.NewReaderSize
public import Proof.bufio.Reader__fillOk
public import Proof.bufio.Reader__ReadSlice
public import Proof.bufio.Reader__ReadLine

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
variable [package_sem : _root_.Perennial.bufio.Assumptions]


theorem bufio.wp_NewReaderOk : bufio.NewReader.specOk (GF := GF) (hG := hG) :=
  bufio.NewReader.wp_proofOk (bufio.NewReader.wp_proofE bufio.NewReaderSize.wp_proofE)

theorem bufio.Reader.wp_ReadLine :
    bufio.Reader.ReadLine.spec (GF := GF) (hG := hG) :=
  bufio.Reader.ReadLine.wp_proof (bufio.Reader.ReadSlice.wp_proof _root_.Perennial.bytes.wp_IndexByte bufio.Reader.fill.wp_proofOk)

end links

end EtcdGrove
end Perennial
