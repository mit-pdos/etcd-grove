/-
The trust boundary of the deployment premise `leasesNoExpiry` (S5 stage A, 2026-12-06): why the
statement holds is in its spec's docstring
(`Spec/go_etcd_io/etcd/server/v3/lease/LeasesNoExpiryUntil.lean`) and
`notes/axiom-review/lease-expired-payload.md`. It replaced `lease.Lease.expired.wp_proof`, whose
statement also gave the clock's meaning of `expired()`'s result, now proved
(`Lease__expired.lean`, `Lease__Remaining.lean`, over `time.Until.atomicSpec`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.LeasesNoExpiryUntil

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- Trust boundary of the deployment premise `leasesNoExpiry` (the remainder of the old axiom
`lease.Lease.expired.wp_proof`): see this file's header and `notes/lease-timing-s5.md` §11. -/
axiom lease.leasesNoExpiryUntil.wp_proof [_root_.Perennial.time.Assumptions] : lease.leasesNoExpiryUntil.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
