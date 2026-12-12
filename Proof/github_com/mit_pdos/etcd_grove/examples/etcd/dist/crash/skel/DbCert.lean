/- Lean-first (no Rocq counterpart).

**D10/D11's image row: a durable backend's image certificate `dbCert`** (I-B, I-L, I-CU, I-S; ledger 2026-12-11,
"D10/D11 image row widened: `dbCert`", its `dsRt` amendment and the `WDOk` entry). What the restart contract reads back
from a backend's data `D` (`srvCrashImageAt`'s rows, `InvCrashImage.lean`; `bootstrap.go:782-842` at the pin
`8b012706e4ed`): the network's image certificate at the stored index (`srvImageOn`), the membership row
(`confAt`/`confRowW`) and the raft-term row `dsRt`.

* `dsRt cl r D`: the stored index is 0, or the raft-term key `(metaIdx D, rt)` is certified (`srvRtCert`; what
  `catchUpWithBackend` reads when the backend is ahead of the WAL, `bootstrap.go:785-802`), or `D` came from a snapshot
  renamed at the provenance `r` K1's `WDOk` carries (`r = some (metaIdx D)`: the WAL's durable commit is at least the
  index, so `catchUpWithBackend` returns at `:785`; I-S, D13/D14).
* `dbCert γ r D`: the three rows, persistent.
* `dbCert_gen`: the certificate is the same at every generation (the backend crosses the crash with it): `srvImageOn`
  by `srvImageM_gen`, the rest global ghost state and pure facts.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (F3+F4, amended by route (a) and `WDOk`; ledger 2026-12-11) **The raft-term row of a backend's data** (I-B, I-S;
`bootstrap.go:782-802` at `8b012706e4ed`): the stored index is 0 (`catchUpWithBackend` returns), or the raft-term key
holds `(metaIdx D, rt)` with `rt ≠ 0` certified for the index (`srvRtCert`: what Go reads, `:791-802`, when the
backend is ahead of the WAL), or `D` is the image renamed at the provenance `r` (`WDOk`'s: the WAL's durable commit is
at least `metaIdx D`, so Go returns at `:785` without reading the key; D13's `wal.go:1122-1130`, D14's `notifyc`). -/
def dsRt (cl : Cluster) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(⌜metaIdx D = W64 0⌝ ∨
    (∃ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf D = some (metaIdx D, rt)⌝ ∗ □ srvRtCert cl (metaIdx D) rt) ∨
    ⌜r = some (uint.nat (metaIdx D))⌝)

instance dsRt_persistent (cl : Cluster) (r : Option Nat) (D : backend.Data) :
    Persistent (dsRt (GF := GF) cl r D) := by
  unfold dsRt; infer_instance

/-- (M2; ledger 2026-12-11, "D10/D11 image row widened: `dbCert`") **A durable backend's image certificate** (I-B, I-L,
I-CU; persistent): what the restart contract reads back from the backend `D` (`srvCrashImageAt`'s rows,
`InvCrashImage.lean`; `bootstrap.go:782-842`): the network's image certificate at its stored index (`srvImageOn`:
`srvRLogLb` of a committed prefix `A`, `mvccImage D (kvModel A)`, the rest buckets, the stored pair a committed entry
`srvCIPair`), the membership row (`confAt`/`confRowW`), and the raft-term row `dsRt` at the provenance `r`. -/
def dbCert (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(srvImageOn γ (metaIdx D) D ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    dsRt γ.cl r D)

instance dbCert_persistent (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCert (GF := GF) γ r D) := by
  haveI : ∀ m, Persistent (confRowW (GF := GF) γ.cl (metaIdx D) D m) := fun m => by
    unfold confRowW; infer_instance
  unfold dbCert; infer_instance

/-- A certificate without provenance (a commit point's new data, `WDOk_payload`'s `r := none`) holds at any
provenance: the third arm of `dsRt` only adds. -/
theorem dsRt_none (cl : Cluster) (r : Option Nat) (D : backend.Data) :
    dsRt (GF := GF) cl none D ⊢ dsRt cl r D := by
  unfold dsRt
  refine or_mono .rfl (or_mono .rfl (pure_mono fun h => ?_))
  cases h

theorem dbCert_none (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCert (GF := GF) γ none D ⊢ dbCert γ r D := by
  unfold dbCert
  exact sep_mono .rfl (sep_mono .rfl (dsRt_none γ.cl r D))

end defs

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The image certificate is the same at every generation** (D10: the durable backend crosses the crash with it):
`srvImageOn` by `srvImageM_gen` (mvcc's `mvccImage_gen`); the membership and raft-term rows are global ghost state
(raft's committed log, `confAt`) and pure facts. Both generations at the Go context `lctx`. -/
theorem dbCert_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCert (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ r D ⊢
      dbCert (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) γ r D := by
  unfold dbCert
  exact sep_mono (srvImageM_gen G L L' γ (metaIdx D) D) .rfl

end gen

end Skel
end etcd_dist
end EtcdGrove
end Perennial
