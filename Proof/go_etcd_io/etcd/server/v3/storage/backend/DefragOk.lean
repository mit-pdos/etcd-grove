/-
**The defragmentation's resources** (#92 landing 2a, `notes/defrag-proof/plan.md` §2(d); ledger 2026-12-18,
"`finishDefrag`'s spec; the defragmentation's specs"): what `Defrag`'s specs hold of the backend beyond `isBackend`.

- `defragRes γ P b`, the resource of `b.defragMu` (`backend.go:140`, held for the whole defragmentation): since
  landing 2a-bis (B1) `InvBackend`'s, `b.db`'s fourth quarter and an eighth of the current generation; the mutex is
  `isBackend`'s (`defragMuOk`, in its file conjunct). The locks the defragmentation takes need no slot: `b.mu`'s,
  `readTx.mu`'s and `defragMu`'s are `isBackend`'s, `safeRangeDeleteMu`'s guard is here (`wp_Lock_guard`).
- `defragKeysOk γ P` (persistent; landing 2a-bis, B4 (c)): the safe-range keys' facts the bulk copy needs, a
  premise of `defragNonBlocking`, `defrag` and `Defrag` (facts of mvcc's parameters and of the data the store
  restored). Until B4 the defragmentation's fields were a premise `defragOk` here; they are `isBackend`'s since
  (`defragFldOk`, `InvBackend.lean`), its histograms the package fact (`backendInit`).
- `dfgDir path j h`: the directory of the database's file `path = d/bn` (`bn` a valid name), `d` (its shared path and a share of its call
  permission) and the claim on every temporary name `tmpNames j [] 1 h` (`createDefragTmpDB`'s), at the file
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

/-- (#92 2a-bis B4 (c)) **The safe-range keys' facts the bulk copy needs** (persistent): the backend's compaction keys'
value records well-formed safe-range keys at the open (`fkVR`'s bit), `key` is safe-range, and a well-formed key fits
bbolt's `MaxKeySize` (`bulkFits_of`'s premises). -/
def defragKeysOk (γ : BNames) (P : BParams) : IProp GF :=
  iprop(∃ g : FkG, fkVR γ g ∗ ⌜g.1.1 = true ∧ P.SB go!"key" = true ∧ ∀ k, P.KV k → k.length ≤ bbolt.maxKeySize⌝)

instance defragKeysOk_persistent (γ : BNames) (P : BParams) : Persistent (defragKeysOk (GF := GF) γ P) := by
  unfold defragKeysOk fkVR; infer_instance

/-- **`bbolt.OptsM.ok` options are those `createDefragTmpDB` copies** (`defragOptsOk`). -/
theorem defragOptsOk_of_ok (o : bbolt.OptsM) (h : o.ok) : defragOptsOk o := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := h
  exact ⟨h1, h2, h5, h6⟩

/-- **The database file's directory and the free temporary names** (see the file header). -/
def dfgDir (path : GoString) (j : Ino) (h : NamesH) : IProp GF :=
  onFs iprop(∃ (R : Roots) (d bn : GoString) (qd qr : Qp), ⌜path = child d bn ∧ NameOk bn⌝ ∗ osInv ∗ osSharedInv R ∗
    osPathS R d (DFrac.own qd) j ∗ osCallPerm (callKey R d) qr ∗ tmpNames j [] 1 h)

end defs

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (#92 row 6a, ledger 2026-12-19 "row 6 stage 6a") **The caller's lend of the defragmentation's exclusive pieces**
(persistent), at the backend's key (`dfKey`, `defragMu`'s): given the key and the caller's resource `L`, the path claim
by the mode (`dfPathC`) and the file's directory with the free temporary names (`dfgDir`), and the way back (the claim
as `finishDefrag` gives it back, the names at some history, for the key and `L`). Two `Defragment` callers may run at
once (`bemu.RLock`); `defrag` applies the lend only after `defragMu.Lock`, the one place that serializes them.
(#92 row 6b-1, ledger 2026-12-19 "row 6 stage 6b-1") The first step keeps the key and the return step gives it back, so
the lender's cell can hold it while lent and one lender excludes another (until then both steps gave it back). Each
step gets a later credit (`defrag`'s from `Lock` and from the defragmentation's call), for a lender whose pieces are in
an invariant. -/
def dfLend (γ : BNames) (md : BMode hlc GF) (path : GoString) (L : IProp GF) : IProp GF :=
  iprop(□ (dfKey γ -∗ L -∗ £ 1 ={⊤}=∗ ∃ (J j : Ino) (h : NamesH),
    dfPathC γ md path J ∗ dfgDir path j h ∗
    (dfPathOut γ md path J -∗ (∃ h' : NamesH, dfgDir path j h') -∗ £ 1 ={⊤}=∗ dfKey γ ∗ L)))

instance dfLend_persistent (γ : BNames) (md : BMode hlc GF) (path : GoString) (L : IProp GF) :
    Persistent (dfLend (GF := GF) γ md path L) := by
  unfold dfLend; infer_instance

end lend

end backend
end EtcdGrove
end Perennial
