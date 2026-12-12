/- Lean-first (no Rocq counterpart).

Proof of `bootstrappedStorage.Close.specTag` (`CloseMDefs.lean`): `(*bootstrappedStorage).Close()` at the backend's mode
tag, over the record's backend's `Close` (`bootstrappedBackend.Close.spec`, at any tag). `bootstrappedStorage__Close.lean`'s
proof with the tag passed through (d4-hsc close, 2026-12-10).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CloseMDefs
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedBackend__Close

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

theorem bootstrappedStorage.Close.wp_proofTag
    (hClose : bootstrappedBackend.Close.spec (GF := GF) (hG := hG)) :
    bootstrappedStorage.Close.specTag (GF := GF) (hG := hG) := by
  intro s sto bk γ P W Pk Pr be t
  wp_start as ⟨Hs, #Hbk, %Hbe, #HB, #HSC, Hopen⟩
  iStructNamed Hs
  wp_auto
  wp_apply hClose sto.backend' bk γ P W Pk Pr be t $$ [Hopen]
  · iframe Hopen; iframe #; ipureintro; exact Hbe
  iapply HΦ
  itrivial

end proof

end EtcdGrove
end Perennial
