/-
**The lease-TTL contracts at `leasePeersOk` are instances of the generic ones** (narrow R1, 2026-12-21; Lean-first, no
Rocq counterpart): `EtcdServer.leaseTimeToLive.specP Pre` and `EtcdServer.LeaseTimeToLive.specP Pre` (the spec files)
take the member's assumption `□ Pre s E` in place of the deployment premise `leasePeersOk`. Under `leasePeersOk` the
trusted `leaseTimeToLive.spec` gives `specP` at the trivial `Pre := fun _ _ => True`, and `LeaseTimeToLive.specP` there
gives `LeaseTimeToLive.spec`, so the existing results are instances of the generic chain (`…P`) and keep their
statements.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseTimeToLive
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__LeaseTimeToLive

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section conv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `leaseTimeToLive.spec` under `leasePeersOk` is `specP` at the trivial assumption. -/
theorem EtcdServer.leaseTimeToLive.specP_of_spec (h : EtcdServer.leaseTimeToLive.spec (GF := GF) (hG := hG))
    (hP : leasePeersOk) :
    EtcdServer.leaseTimeToLive.specP (GF := GF) (hG := hG) (fun _ _ => iprop(True)) := by
  intro s E ρ γr γl ctx cd r dq v m
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, -⟩ HΦ
  iapply (h hP s E ρ γr γl ctx cd r dq v m) $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13]
  · iframe
  iexact HΦ

/-- `LeaseTimeToLive.spec` under `leasePeersOk` is `specP` at the trivial assumption. -/
theorem EtcdServer.LeaseTimeToLive.specP_of_spec (h : EtcdServer.LeaseTimeToLive.spec (GF := GF) (hG := hG))
    (hP : leasePeersOk) :
    EtcdServer.LeaseTimeToLive.specP (GF := GF) (hG := hG) (fun _ _ => iprop(True)) := by
  intro s E ρ γr γl ctx cd tok r dq v n m
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18, -⟩ HΦ
  iapply (h hP s E ρ γr γl ctx cd tok r dq v n m)
    $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18]
  · iframe
  iexact HΦ

/-- `LeaseTimeToLive.specP` at the trivial assumption gives `LeaseTimeToLive.spec` (whose `leasePeersOk` it does not
use). -/
theorem EtcdServer.LeaseTimeToLive.spec_of_specP
    (h : EtcdServer.LeaseTimeToLive.specP (GF := GF) (hG := hG) (fun _ _ => iprop(True))) :
    EtcdServer.LeaseTimeToLive.spec (GF := GF) (hG := hG) := by
  intro _ s E ρ γr γl ctx cd tok r dq v n m
  iintro %Φ ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16, H17, H18⟩ HΦ
  iapply (h s E ρ γr γl ctx cd tok r dq v n m)
    $$ [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18]
  · iframe
    iintro !>
    itrivial
  iexact HΦ

end conv

end EtcdGrove
end Perennial
