/- The ordinary lessor contracts with the domain callback exposed.
The lease bucket and commit contract are unchanged. -/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Grant
public import Proof.go_etcd_io.etcd.server.v3.lease.RevokeAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api srvApi

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

abbrev lease.lessor.Grant.specDomain : Prop :=
  ∀ D : Option (IProp GF),
  ∀ (lp : Loc) (γl : GName) (id ttl : w64) (L : List w64) (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64)
    (P : IProp GF) (f : GoFunc) (T Ln R : IProp GF) (Rb : GMap GoString backend.BktData → IProp GF)
    (RbP : GMap GoString backend.BktData → GoString → GoString → IProp GF)
    (rb : GMap GoString backend.BktData) (Pre Q Post : IProp GF) (U : List w64) (w : Option lease.LWin) (ε : Nat) (τ0 : Rat)
    (BL : Loc → backend.RView → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗ lease.lessorInv lp γl ∗
      lease.lessorCfg lp ∗ lease.lessorBackend lp P #f T Ln R Rb RbP BL ∗ lease.leaseOwnW γl L I w ∗
      lease.domainIn D γl L (L ++ [id]) (id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L) ∗ csContractA P f Pre Q Post BL ∗ T ∗ Ln ∗ R ∗ Rb rb ∗
      lease.leaseGranted γl id ∗ lease.leaseEver γl U ∗ (lease.lessorModeIs γl true ∨ ⌜id ∉ U⌝) ∗
      lease.epochHalf γl ε ∗ (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗
      (lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε τ0)) ∗
      □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        lease.ttlRec γl id (sint.Z (lease.grantTTL mt ttl))) ∗
      (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗
        RbP rb (u64Le id).reverse (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty
      @!! go!"Grant")) (Val #id)) (Val #ttl))
  {{ (l : Loc) (err : GoInterface), RET (PairV #l #err); R ∗ Ln ∗ lease.epochHalf γl ε ∗
      ((⌜err ≠ GoInterface.nil ∧ (id = W64 0 ∨ 946080000 < sint.Z ttl ∨ id ∈ L)⌝ ∗
        lease.lessorErrIs err ∗ lease.leaseOwnW γl L I w ∗ lease.domainOut D γl L ∗ Pre ∗ Rb rb ∗
        lease.leaseEver γl U) ∨
      (⌜err = GoInterface.nil ∧ l ≠ null ∧ id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ ∗
        lease.leaseOwnW γl (L ++ [id]) I w ∗ lease.domainOut D γl (L ++ [id]) ∗ Post ∗
        lease.lsF go!"ID" l ↦□ id ∗ lease.leaseLiveFrom γl 0 id l ∗
        ∃ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lsF go!"ttl" l ↦□ lease.grantTTL mt ttl ∗
        Rb (mvcc.rbSet rb mvcc.leaseName (u64Le id).reverse
          (lease.leaseEnc id (lease.grantTTL mt ttl) (W64 0))) ∗
        lease.leaseEver γl (U ++ [id]) ∗ lease.leaseReqIs γl id ttl)) }}

abbrev lease.lessor.Revoke.specDomain : Prop :=
  ∀ D : Option (IProp GF), lease.lessor.Revoke.specAt (GF := GF) (hG := hG)
    (fun B _ => backend.rbPart B.γB (· = mvcc.leaseName))
    (fun _ P Y => iprop(|={⊤}=> P ∗ Y)) D

end spec

end EtcdGrove
end Perennial
