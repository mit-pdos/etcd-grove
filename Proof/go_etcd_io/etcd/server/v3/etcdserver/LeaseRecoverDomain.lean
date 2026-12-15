/- Lessor recovery with a domain callback at snapshot installation. -/
module
public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Recover
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDomain

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

abbrev lease.lessor.Recover.applyDomain : Prop :=
  ∀ D : Option (IProp GF),
  ∀ (lp : Loc) (γl : GName) (oldbe : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (qo : Qp)
    (S : GoString → Prop) (r : GMap GoString backend.BktData) (rd rd0 : GoFunc) (L : List w64)
    (I : GMap go_etcd_io.etcd.server.v3.lease.LeaseItem w64) (mono : Bool)
    (recs : List (w64 × w64 × w64)) (U : List w64) (reqOf : w64 → w64) (Lr : List w64) (ε : Nat)
    (Pr : GMap GoString backend.BktData → IProp GF),
  S go!"lease" → mvcc.leaseParams d.P →
  backend.bktEnts ((r.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc →
  (mono = true → ∀ id ∈ L, id ∈ recs.map (·.1)) → (∀ id ∈ recs.map (·.1), id ∈ U → id ∈ L) →
  (∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1) → Lr.Perm (recs.map (·.1)) →
  (∀ x ∈ recs, x.2.2 = W64 0) → (∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
      lease.lessorInv lp γl ∗ lease.lessorCfg lp ∗ lease.lessorModeIs γl mono ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl U) ∗
      □ ([∗list] x ∈ recs, ⌜x.1 ∉ U⌝ ∨ lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x => (x.1, x.2.1))⌝ -∗ ∀ mt : w64,
        lease.lF go!"minLeaseTTL" lp ↦□ mt -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL mt tr))) ∗
      lease.lessorBeOn lp oldbe ∗ lease.leaseOwn γl L I ∗ lease.domainIn D γl L Lr True ∗
      lease.rdOwn γl rd0 ∗ □ ([∗list] id ∈ recs.map (·.1), lease.leaseGranted γl id) ∗
      backend.isBackend d.γB d.P W Pk d.be Pr ∗ backend.bOpen d.γB qo ∗ ownToks d.γB.wb 2 ∗
      backend.rbPart d.γB S r ∗ lease.epochHalf γl ε ∗ lease.epochEnded γl ε ∗
      backend.rbUpdS Pr S r (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) }}
    (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
      go!"Recover")) (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be)))
      (Val #rd))
  {{ RET #(); lease.lessorBeOn lp d.be ∗ lease.leaseOwn γl Lr ∅ ∗
      (if recs = [] then iprop(True) else lease.leaseEver γl (U ++ recs.map (·.1))) ∗
      □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
      lease.domainOut D γl Lr ∗ lease.rdOwn γl rd ∗
      backend.bOpen d.γB qo ∗ lease.epochHalf γl ε ∗
      backend.rbOwnIn d.γB S (r.insert go!"lease" ((r.lookup go!"lease").getD ∅)) ∗
      ∃ (i : Nat) (ls : List Loc) (mt : w64), ⌜ls.length = recs.length⌝ ∗
        lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
        lease.lessorAt γl i (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs) }}

end proof
end EtcdGrove
end Perennial
