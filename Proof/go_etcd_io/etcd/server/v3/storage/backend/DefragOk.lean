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

end backend
end EtcdGrove
end Perennial
