/-
The trust boundary: `addPeerToProber` (untranslated; D39), from its `implOk` axiom (etcd-grove#94).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/- **Trust boundary** (rafthttp stage 6c, D39, the user's choice): `addPeerToProber`
(`probing_status.go`) builds the probe URLs (`us[i] + ProbingPrefix`, reading `us`), adds them to the
prober `p` (`github.com/xiang90/probing`, untranslated: its goroutine `GET`s them on the transport's
round tripper and records round trips), and, if the prober has the peer, starts
`monitorProbingStatus`, a goroutine that logs and observes `rttSec`: neither calls into `Raft`, and
neither panics. The prober's requests are why the spec asks for each address's protocol (`ImplOk.lean`). -/
/-- `rafthttp.addPeerToProber.spec` from its trust-boundary axiom `rafthttp.addPeerToProber.implOk`
(`ImplOk.lean`) on the body the `Assumptions` pin the entry to (etcd-grove#94 N batch, 2026-12-15; until
then this was the axiom, documented above, and false of any prober and vector:
`notes/specs-only/ledger.md`). -/
theorem rafthttp.addPeerToProber.wp_proof
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions] :
    rafthttp.addPeerToProber.spec (GF := GF) (hG := hG) := by
  intro lg p id us dq ss name h Hne Hpl Hid Hh
  wp_start as Hpre
  wp_apply (rafthttp.addPeerToProber.implOk_lit lg p id us dq ss name h Hne Hpl Hid Hh) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
