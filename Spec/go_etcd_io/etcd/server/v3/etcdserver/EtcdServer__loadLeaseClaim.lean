/-
`s.loadLeaseClaim(be)`: `leaseClaimLatest` from the backend's claim record
(`schema.ReadLeasePrimaryClaim(be.ReadTx())`), and the lessor demoted unless that claim is its own.
(lease timing S5 stage B, #90, 2026-12-06; the fork's `lease_primary.go` at etcd `102a12b5d8`; the
first slice, safety: ledger 2026-12-06 "the fix's lease-primary functions"). Lean-first; vocabulary
`InvLeasePrimary.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvLeasePrimary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindexAny
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimKeyTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ServerOnDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.loadLeaseClaim(be)`** (`NewServer`, `applySnapshot`), at the server's claim fields and its lessor
(`lessorOk`), with a backend `be` whose `ReadTx()` is a meta reader for the caller's reader token `RT`
(`metaReadTxAny`, as `DetectSchemaVersion`'s): it returns the token. (Lease timing S5 stage B, the claim tie's
ghost, ledger 2026-12-07) With the apply thread's half of the claim ghost `γcl` (at any `c`): it makes
`leaseClaimLatest` the claim it loads, the ghost's halves with it; that claim is the claim of the backend's log `A₀`
in the auth mode `on` (`srvClaimM γr A₀`). (Claim tie step 4, A3, ledger 2026-12-08) The reader's claim reads
return the stored bytes `v` (`claimReadTxV`), whose number is that claim (the caller's, from `dbImage`'s claim);
until then a meta reader (`metaReadTxAny`) and the backend's log pinned by its stored index.
(#90 S7b, pg36, ledger 2026-12-11 pg35, option (B)) The case `inst`: `none` at the starts (`NewServer`, the restart),
before the applied index's invariant exists, with the apply thread's half as above; `some E` at the snapshot install
(`applySnapshot`), after it: the thread's `¼` of `E.γcl`, T3′'s floor's `¼` inside the applied index's invariant
(`srvAppliedInvM s E γr`, `appliedFloor`), raised with the claim, which only moves forward
(`c ≤ srvClaimM γr A₀`). -/
abbrev EtcdServer.loadLeaseClaim.spec : Prop :=
  ∀ {NX : Prop} (inst : Option (apply.AEnv GF)) (s : Loc) (γk : KVNames) (γcl : GName) (lg on : Bool) (l : GoInterface) (bi : GoInterfaceOk) (RT : IProp GF) (c : w64)
    (γr : ReadNames) (A₀ : List EntryModel) (v : Option GoString) (γl0 : GName),
  claimNum v = srvClaimM γr A₀ →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ srvLeaseClaimInv s γcl γk γl0 ∗
      (match inst with
        | none => dghostVar γcl (DFrac.own (1 : Qp).half) c
        | some E => ⌜γcl = E.γcl ∧ uint.Z c ≤ uint.Z (srvClaimM γr A₀)⌝ ∗
            dghostVar γcl (DFrac.own (1 : Qp).half.half) c ∗ srvAppliedInvM s E γr) ∗ srvLessorAddr s ↦□ l ∗ lessorOk γk lg on l NX ∗ RT ∗
      □ ({{ True }} (App (Val #(methods bi.ty go!"ReadTx" bi.v)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); claimReadTxV rt RT v }}) }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"loadLeaseClaim")) (Val #(GoInterface.ok bi)))
  {{ RET #(); RT ∗ dghostVar γcl (DFrac.own (match inst with | none => (1 : Qp).half | some _ => (1 : Qp).half.half))
      (srvClaimM γr A₀) }}

end spec

end EtcdGrove
end Perennial
