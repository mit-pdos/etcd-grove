/-
`etcdmain.startEtcd` (`server/etcdmain/etcd.go:179`). (p2-su-start, 2026-12-25) Lean-first, no Rocq counterpart.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.StartEtcdDefs
public import Proof.go_etcd_io.etcd.server.v3.verify.Env

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- **`startEtcd(ec)`**, in the shape `startEtcdOrProxyV2` calls it by: for a state of the flags with one client address and no metrics address
(`startMore`), whose member's storage gives what `NewServer` needs (`memberStart.law`), and the rights to listen on its peer and client addresses. `ETCD_VERIFY` is unset, as
`embed.StartEtcd` needs. -/
abbrev etcdmain.startEtcd.spec (Ap : List _root_.Perennial.net.url.URL → IProp GF) (Ac : _root_.Perennial.net.url.URL → IProp GF)
    (Er : GoInterface → IProp GF) (G W : Loc → IProp GF) : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30 - 1)] (Fm : IProp GF) (s : etcdmain.MainSt) (d : etcdmain.StartPick) (ws : List GoString) (R : Fs.Roots) (qc : Qp) (D : etcdmain.DataDir),
  etcdVerifyUnset (hG := hG) → etcdmain.startMore s d → etcdmain.memberStart.law (GF := GF) (hG := hG) Fm s d R qc D Er G →
  etcdmain.startEtcd.law (GF := GF) (hG := hG)
    iprop(isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.embed ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.osutil ∗
      Ap (etcdmain.startURLs s).listenPeer ∗ Ac (netutil.peerURLOf s.vals.listenClient) ∗ Fm)
    (etcdmain.startRet s d Er W) s ws R qc D

end spec

end EtcdGrove
end Perennial
