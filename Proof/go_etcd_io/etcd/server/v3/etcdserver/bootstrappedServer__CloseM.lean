/- Lean-first (no Rocq counterpart).

Proof of `bootstrappedServer.Close.specTag` (`NewServerLentDefs.lean`): `(*bootstrappedServer).Close()` at the backend's
mode tag, over the record's storage's `Close` at the tag (`bootstrappedStorage.Close.specTag`). `bootstrappedServer__Close.lean`'s
proof with the tag passed through (d4-hsc close, 2026-12-10).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CloseMDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrappedServer.Close.wp_proofTag
    (hClose : bootstrappedStorage.Close.specTag (GF := GF) (hG := hG)) :
    bootstrappedServer.Close.specTag (GF := GF) (hG := hG) := by
  intro b bs sto bk γ P W Pk Pr be t
  wp_start as ⟨Hb, #Hsto, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  iStructNamed Hb
  wp_auto
  wp_apply hClose bs.storage' sto bk γ P W Pk Pr be t $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
