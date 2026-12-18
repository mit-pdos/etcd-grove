/-
**The defragmentation's resources** (#92 landing 2a, `notes/defrag-proof/plan.md` §2(d); ledger 2026-12-18,
"`finishDefrag`'s spec; the defragmentation's specs"): what `Defrag`'s specs hold of the backend beyond `isBackend`.

- `defragRes γ P b`, the resource of `b.defragMu` (`backend.go:140`, held for the whole defragmentation): `True` for
  now. Planned (ledger 2026-12-18, "`finishDefrag`'s spec; the defragmentation's specs", open item B1): the quarter of
  `b.db` the swap writes with, which `srdRight` holds today and which `defragBlocking` (no `safeRangeDeleteMu` lock)
  cannot get. The locks the defragmentation takes need no slot: `b.mu`'s and `readTx.mu`'s guards are `isBackend`'s,
  `safeRangeDeleteMu`'s is here (`wp_Lock_guard`).
- `defragOk γ P b` (persistent): `b.defragMu` a mutex guarding `defragRes`, `safeRangeDeleteMu`'s guard (the
  safe-range delete right), `b.nonBlockingDefrag`'s value, `b.bopts` and the options `createDefragTmpDB` copies and
  `finishDefrag` reopens with, the histogram `defragSec`. Nothing writes those fields after `newBackend`; `New`'s post
  is to give it (not yet: the ledger's open item B4).
- `dfgDir path j E h`: the directory of the database's file `path`, `d` (its shared path and a share of its call
  permission) and the claim on the free temporary names `tmpNames j E 1 h` (`createDefragTmpDB`'s), at the file
  extension's instances.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragTmp
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__createDefragTmpDB
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__finishDefrag

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Fs go_etcd_io.etcd.server.v3.storage.backend

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`b.defragMu`'s resource** (see the file header). -/
def defragRes (_γ : BNames) (_P : BParams) (_b : Loc) : IProp GF :=
  iprop(True)

/-- **The defragmentation's persistent facts** (see the file header). -/
def defragOk (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(□ ∃ (γm : internal.sync.LockNames) (nb : Bool) (bo : Loc) (o : bbolt.OptsM),
    bF go!"nonBlockingDefrag" b ↦□ nb ∗ sync.isMutex γm (bF go!"defragMu" b) (defragRes γ P b) ∗
    sync.isRWMutexGuard (bF go!"safeRangeDeleteMu" b) (srdRight γ b) ∗
    bF go!"bopts" b ↦□ bo ∗ onFs (bbolt.optsAtNoErr bo DFrac.discard o) ∗ ⌜o.ok ∧ defragOptsOk o⌝ ∗
    (⌜o.logger = GoInterface.nil⌝ ∨ onFs (bbolt.boltLogger o.logger)) ∗ defragHist)

instance defragOk_persistent (γ : BNames) (P : BParams) (b : Loc) : Persistent (defragOk (GF := GF) γ P b) := by
  unfold defragOk; infer_instance

/-- **The database file's directory and the free temporary names** (see the file header). -/
def dfgDir (path : GoString) (j : Ino) (E : List GoString) (h : NamesH) : IProp GF :=
  onFs iprop(∃ (R : Roots) (d bn : GoString) (qd qr : Qp), ⌜path = child d bn⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpNames j E 1 h)

end defs

end backend
end EtcdGrove
end Perennial
