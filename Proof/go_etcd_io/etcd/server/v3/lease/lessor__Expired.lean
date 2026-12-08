/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Expired.lean` (lease-fix5, #90, 2026-12-08).
Lean-first (no Rocq counterpart).

**Unfinished** (`sorry`): the proof is `Lookup`'s (the read lock, the map's lookup, `lessorMu` back)
with `Lease.expired`'s steps inside the lock (`Renew`'s second check, under the write lock, is the
pattern: its `leaseMetaAt` share out of `lessorMu`, `Remaining` with the lease's token). It is left
until the level question of `notes/lease-fix5-race.md` ("Levels") is decided, which may change the
token the spec takes.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Expired

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem lease.lessor.Expired.wp_proof : lease.lessor.Expired.spec (GF := GF) (hG := hG) := by
  sorry

end proof

end EtcdGrove
end Perennial
