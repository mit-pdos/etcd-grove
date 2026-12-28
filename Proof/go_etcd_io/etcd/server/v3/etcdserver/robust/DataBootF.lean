/- Lean-first (no Rocq counterpart).

**The data store's allocation at a first start** (`dataBootF`, issue #92 item 4, `I_comp_boot_fresh`; H7-d11's
"`dataBootF` allocates it"): from the data directory at rest for a fresh member (`dataIdle … false`), the crash's carry
(`dataCarry … false`), the member's half of the lifecycle and the snapshot directory's map authority (`compX.unborn`'s
left arm), the store `isDataStore` at `.first` and code's side `dataCodeF`.

What it takes as hypotheses, not from `compDiskF` (so that the comp boot's assembly is the only place a ruling on
#92 7575710053's gaps changes):
- the lifecycle's tie at the member's stage, `freshTie cl.C d b` (gap 2: the carry gives a `b'` with the tie, which the
  member moves the lifecycle to only behind the `.none` guard);
- the snapshot directory's map authority at `c.γd`, whole and empty (gap 1: `compDiskF` has no `snapLoc = some c.γd`),
  handed back (D26 (b) D4, #92 7609291060, 2026-12-11: with `d.snaps` gone it refutes nothing here; D6 revisits it);
- the whole call permission of the data directory's key (`compLeft_split`'s first arm, `dataCodeF`'s), which refutes
  `dataIdleFresh`'s third arm (`member/snap` left by a crash: its `dataSnapCall` holds a share of the same key). That
  arm, `compLeft_split`'s spine arm, is `dataBootF_snapLeft` (#92 "gap 4": the store at `.first`'s leftover body
  `dataFirstLeft`, code's side `dataCodeF`'s spine arm `dataCodeFS`; proving-2 #92 7577585910); `dataBootF_rows` takes
  either.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

section bootF
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- A root's whole call permission excludes any other share of its key. -/
theorem osCallPerm_one_excl (L : GooseLocalGS GF) (r : GoString) (q : Qp) :
    osCallPerm (L := L) r 1 ∗ osCallPerm (L := L) r q ⊢ False := by
  iintro H
  ihave H := (osCallPerm_split (L := L) r 1 q).2 $$ H
  ihave %hv := osCallPerm_valid (L := L) r (1 + q) $$ H
  exfalso
  have hq := q.2
  rw [Qp.le_iff] at hv
  simp only [Qp.val_add, Qp.val_one] at hv
  grind

end bootF

end Robust
end EtcdGrove
end Perennial
