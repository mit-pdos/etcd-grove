/-
**The interim bootstrap axioms at the real HTTP boundary** (etcd-grove#94 pinH, interp-reach, 2026-12-16; ledger of that
date, "bootstrap axioms over `Q`"). The axioms `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved` and `wp_proof_dist` are
stated for every reading `Q` of the HTTP boundary's sealed predicates at which the net/http axioms `bootstrap` reaches
hold (`BootHttpQ.lean`); here each is applied at the literal record `httpPredsLit`, the premises discharged by those
axioms (`transport.NewTimeoutTransport.implOk`; for the clusters with other members also `http.ClientGet_implOk`,
`http.ReadAll_resp_okP`, `http.RespClose_implOk`), giving the statements the axioms had until then
(`bootstrap.specOne`, `specRestart`, `specUnserved`, `specDist`: `transport.peerRtOkP httpPredsLit` is `transport.peerRtOk`, `rfl`).
Linking (CLAUDE.md, "Import tiers"): it applies axioms of proof modules.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapOne
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRestart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapUnserved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.bootstrapDist
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [snap_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]
-- (net/http's, transport's and io's `Assumptions`, which the net/http axioms take, follow from the package's: its
-- translation imports them, transitively)

/-- `bootstrap.rtQ` at the literal record: `transport.NewTimeoutTransport.implOk` (`implOk_P`, without its first conjunct). -/
theorem bootstrap.rtQ_lit : bootstrap.rtQ (GF := GF) (hG := hG) httpPredsLit :=
  transport.NewTimeoutTransport.implOk_P

/-- `bootstrap.peerGetQ` at the literal record: `http.ClientGet_implOk`, `http.ReadAll_resp_okP`,
`http.RespClose_implOk`. -/
theorem bootstrap.peerGetQ_lit :
    bootstrap.peerGetQ (GF := GF) (hG := hG) httpPredsLit :=
  fun H => ⟨bootstrap.clientGetQ_of _ H (http.ClientGet_implOk H), http.ReadAll_resp_okP H, http.RespClose_implOk H⟩

/-- `bootstrap.wp_proofOne` at the literal record: `bootstrap.specOne`, the axiom's statement until 2026-12-16. -/
theorem bootstrap.wp_oneLit [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    bootstrap.specOne (GF := GF) (hG := hG) :=
  bootstrap.wp_proofOne httpPredsLit bootstrap.rtQ_lit

/-- `bootstrap.wp_proofRestart` at the literal record: `bootstrap.specRestart`, the axiom's statement until
2026-12-16. -/
theorem bootstrap.wp_restartLit [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    bootstrap.specRestart (GF := GF) (hG := hG) :=
  bootstrap.wp_proofRestart httpPredsLit bootstrap.rtQ_lit

/-- `bootstrap.wp_proofUnserved` at the literal record: `bootstrap.specUnserved`, the axiom's statement until
2026-12-16. -/
theorem bootstrap.wp_unservedLit [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    bootstrap.specUnserved (GF := GF) (hG := hG) :=
  bootstrap.wp_proofUnserved httpPredsLit bootstrap.rtQ_lit bootstrap.peerGetQ_lit

end link

section linkDist
open Net
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]
variable [snap_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- `bootstrap.wp_proof_dist` at the literal record: `bootstrap.specDist`, the axiom's statement until 2026-12-16. -/
theorem bootstrap.wp_distLit [π : Net.NetProtoGS] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    bootstrap.specDist (GF := GF) (hG := hG) :=
  bootstrap.wp_proof_dist httpPredsLit bootstrap.rtQ_lit bootstrap.peerGetQ_lit

end linkDist

end EtcdGrove
end Perennial
