/-
Re-export of `TransportErrEtcdCore.lean` (#99 gate (B2), 2026-12-19): the axiom with its pin-gate witness, so that every
Lean run walking the axiom sees the witness (`etc/PinCheck.lean`, "G-6"; consistency-only: `Proof/net/http/Interp.lean`).
Importers import this module.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.TransportErrEtcdCore
public import Proof.net.http.WitErrEtcd
