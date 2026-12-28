/-
The proof of `newMuxConn`.
-/
module

public import Spec.github_com.soheilhy.cmux.newMuxConn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]
variable [π : NetProtoGS]

theorem cmux.newMuxConn.wp_proof : cmux.newMuxConn.spec (GF := GF) (hG := hG) := by
  intro ii Rd
  wp_start as HRd
  iapply wp_fupd
  wp_auto
  iStructNamed «$r0»
  iStructNamed buf
  ipersist Conn
  ipersist source
  imodintro
  iapply HΦ
  unfold cmux.isMuxConn cmux.isBufSrc cmux.sniffReady
  iframe Conn source
  iexists .live, [], W64 0, W64 0, false
  iframe
  iapply bytes.ownBuffer_new
  iframe

end proof

end EtcdGrove
end Perennial
