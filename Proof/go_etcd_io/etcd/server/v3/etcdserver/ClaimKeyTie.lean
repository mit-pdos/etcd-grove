/-
**The backend's claim key and the claim ghost** (lease timing S5 stage B, #90, the claim tie's ghost, piece 1,
ledger 2026-12-07): the two `sorry`s of the piece, both "claim tie step 4 (backend claim key)". The claim
`ApplyLeasePrimary` reads under the batch lock, and the claim `loadLeaseClaim` loads at boot and after a
snapshot, are the claim the ghost names: (a) `srvClaimKey_tie`, the claim under the batch lock is the ghost's;
(b) `srvClaimLoad_tie`, the claim a loaded backend holds is the claim of its log `A₀` (`srvClaimM on γr A₀`),
`A₀` pinned by the backend's stored consistent index (`metaIs D m`, `m.1 = ai0 + |A₀|`) and `srvRLogLb γr.raft A₀`
(ledger 2026-12-07, the helper (b) decision). Step 4 of the claim tie proves it from an invariant of the backend's
`Meta` key `leasePrimaryClaim` (the backend's claim record is the claim ghost's, and a loaded backend's that of its
ghost log), which replaces this file.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section tie
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The backend's claim key holds the claim ghost** (claim tie step 4 (backend claim key), `sorry`):
`schema.UnsafeReadLeasePrimaryClaim`, under the batch lock of the server's current backend (`claimRangeSpec`'s
token `Tok`), with the apply thread's half of the claim ghost `γcl` at `c` (pinned by the server's claim
invariant, which holds the other half), reads the number `c` (`ApplyLeasePrimary`'s `prev`). -/
theorem srvClaimKey_tie :
    ∀ (r : GoInterfaceOk) (Tok : IProp GF) (s : Loc) (γcl : GName) (c : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        □ claimRangeSpec r Tok ∗ Tok ∗ srvLeaseClaimInv s γcl ∗ dghostVar γcl (DFrac.own (1 : Qp).half) c }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim))
        (Val #(GoInterface.ok r)))
    {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok);
        ⌜index = c⌝ ∗ Tok ∗ dghostVar γcl (DFrac.own (1 : Qp).half) c }} := by
  sorry -- claim tie step 4 (backend claim key)

/-- **A loaded backend's claim key is its log's claim** (claim tie step 4 (backend claim key), `sorry`; helper (b)
of the piece-1 ledger entry): `schema.ReadLeasePrimaryClaim`, through a meta reader `rt` of the backend whose data
`D` stores the consistent index `m.1`, the end of the committed log through `A₀` (`m.1 = ai0 + |A₀|`, with
`srvRLogLb γr.raft A₀`: so `A₀` is a function of the backend), returns the record whose claim (`claimOf`) is the
apply thread's claim after `A₀` in the auth mode `on` (`srvClaimM on γr A₀`). Step 4 proves it from the backend's
claim-key invariant (the reader `rt` tied to `D`); the read itself is `hR`'s. -/
theorem srvClaimLoad_tie (_hR : schema.ReadLeasePrimaryClaim.spec (GF := GF) (hG := hG)) :
    ∀ (rt : GoInterfaceOk) (RT : IProp GF) (on : Bool) (γr : ReadNames) (A₀ : List EntryModel)
      (D : backend.Data) (m : MetaCI),
    metaIs D m → uint.Z m.1 = uint.Z γr.raft.ai0 + A₀.length →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
        metaReadTxAny rt RT ∗ RT ∗ srvRLogLb γr.raft A₀ }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.ReadLeasePrimaryClaim))
        (Val #(GoInterface.ok rt)))
    {{ (index member : w64) (ok : Bool), RET (PairV (PairV #index #member) #ok);
        ⌜claimOf index ok = srvClaimM on γr A₀⌝ ∗ RT }} := by
  sorry -- claim tie step 4 (backend claim key)

end tie

end EtcdGrove
end Perennial
