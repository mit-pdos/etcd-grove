/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M4-B; branch `robust-m4-data/2026-12-09`, not for landing).** The data component's restart:
the born store allocated at the next generation from the crash law's born output (`dataBoot_born`), the pieces of the
restart open the component can prove without the Go calls (`dataPin_addPk`: the commit invariant registered in the
handles' registry; `dataRunOpen_split`: `run false`'s closed file and payload lent to the open, `run true` rebuilt from
the open's keep; the recovery rename's abstract step, `dataRecoverAbs`, and its crash, `dataAbsCrash_ren`), and the
image fact at the end (`dataImageOk`, `imageOk_of_certs` keeping the payload). Defs tier: no Go call is proved here.

Findings for the lead (`robust/SCAFFOLD.md`, section "M4-B"):
- the crash law dropped the client's payload `KBc` (D1, 2026-12-09: now carried, `dataCarry`'s born arm at the
  backend the crash left; `dataBoot_born` takes it from there);
- `γdb` and `γk` cannot be fixed for the component's life: the crash carries neither half of `γdb` nor the shot `γk`,
  and a recovery rename moves `db` to a new inode (D2, 2026-12-09: both are now `DataG`'s, per generation);
- `run false`'s file was `fileHoldsMDur`, which the crash-mode `Open` cannot take (D3, 2026-12-09: now
  `fileHoldsMDurS`); the crash leaves `dataBkLeft` (`S ∨ CI`), so `dataBoot_born` takes the carry's `dbLive D` (D7; until then a premise `D ≠ ∅`) to refute the torn-`init`
  arm (the settled arm `C` gives `S`, `fileHoldsMDurC_S`);
- `run false` held no half of the `γpk` pin, so the open could not set it (D4, 2026-12-09: the pins are registries, a
  pin per open, `dataPin_addPk` registers the open's handle; `dataBoot_born` hands out no pin half);
- `DataPh` has no sub-state for a restart open in flight (the crash-mode open's record from its commit point to the
  commit invariant, `bkOpenRow`) nor for the recovery's stopped/renamed backend (`bkRenRow`); without them the
  restart open cannot be a component spec over `isDataStore` (D5, 2026-12-09: `DataPh.ropen` and `DataPh.ren j`, with
  their crash cases in `dataBody_crash`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.ImageOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend

/-! ## The recovery's abstract step (pure) -/

section pure
variable [GooseExts]

/-- **The recovery rename's outcome** (`OpenSnapshotBackend`, `storage/backend.go:66-79`: `<j>.snap.db` renamed over
`db`): the backend is the renamed image's data `Ds`. (D13 (1a), applied by H7 for proving-2, 2026-12-09: keyed by
the image's data `Ds`, `notes/specs-only/ledger.md`; D26 (b) D3/D4, #92 7609291060, 2026-12-11: the recovery reads it
off the take's mark, the registry `γs` and `d.snaps` are gone.) -/
def dataRecoverAbs (d : DataAbs) (Ds : backend.Data) : DataAbs := { d with db := some Ds, pend := none }

/-- **The rename in flight, as a pending commit**: before `syncDir` (`backend.go:75`) a crash keeps the old `db` or the
image's data, which is `DataAbs.pend`'s outcome set. -/
def dataRenPend (d : DataAbs) (Ds : backend.Data) : DataAbs := { d with pend := some Ds }

theorem dataAbsCrash_ren {d d' : DataAbs} {Ds : backend.Data} (hr : d.rest)
    (h : dataAbsCrash (dataRenPend d Ds) d') :
    d' = d ∨ d' = { d with db := some Ds, pend := none } := by
  unfold dataRenPend at h
  unfold DataAbs.rest at hr
  rcases h with rfl | ⟨D, hD, rfl⟩
  · left; cases d; simp_all
  · right; simp only [Option.some.injEq] at hD; subst hD; rfl

end pure

/-! ## The born store at a restart -/

/-! ## The restart open's component-side steps -/

/-! ## The image fact at restart -/

end Robust
end EtcdGrove
end Perennial
