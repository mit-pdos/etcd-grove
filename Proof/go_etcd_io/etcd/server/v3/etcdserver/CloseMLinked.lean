/- Lean-first (no Rocq counterpart).

**The error paths' `Close` at the backend's mode tag, linked** (d4-hsc close, 2026-12-10; D5 of #92):
`bootstrappedServer.wp_CloseTag` closes `bootstrappedServer.Close.specTag` (`NewServer.wp_proofLent`'s `hBSCM`) over the
linked `bootstrappedBackend.wp_Close` (`Link.lean`), through the tagged proofs of the storage's and the server's
`Close`. The plain `bootstrappedServer.wp_Close` stays in `Link.lean` (also `bootstrappedServer.Close.spec_of_specTag`
of this one).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedStorage__CloseM
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedServer__CloseM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrappedStorage.wp_CloseTag :
    bootstrappedStorage.Close.specTag (GF := GF) (hG := hG) :=
  bootstrappedStorage.Close.wp_proofTag bootstrappedBackend.wp_Close

theorem bootstrappedServer.wp_CloseTag :
    bootstrappedServer.Close.specTag (GF := GF) (hG := hG) :=
  bootstrappedServer.Close.wp_proofTag bootstrappedStorage.wp_CloseTag

end linked

end EtcdGrove
end Perennial
