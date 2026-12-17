/-
Re-export of `NetErrCore.lean` (etcd-grove#94 pinH H1v, 2026-12-16): the axiom with its pin-gate witness, so that every
Lean run walking the axiom sees the witness (`etc/PinCheck.lean`, "G-6"; consistency-only: `Proof/net/http/Interp.lean`).
Importers keep importing this module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.NetErrCore
public import Proof.net.http.WitErr
