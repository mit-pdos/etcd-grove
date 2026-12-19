/-
`defragdbAndTrackLastKeys(odb, tmpdb, limit)` (`backend.go:871`): the non-blocking defragmentation's bulk
copy (defrag plan step 2, 2026-12-17; `notes/defrag-proof/plan.md`). It begins a write transaction on the
temporary database and a read transaction on the live one, copies every registered safe-range bucket of the
live data into the temporary database (committing and reopening the write transaction every `limit`
entries), records each copied bucket's last (largest) key, commits, syncs the temporary database, and
returns the recorded keys.

Stated over bbolt's API, as `backend.catchUpDefrag.spec`: the live database is reached only through one
`odb.Begin(false)`, a parameter spec whose result `D` satisfies the caller's `Pd` (`defragNonBlocking` meets
it with `BeginGlue`'s hook, which records `D` in the defragmentation mark); the temporary database is owned
(empty, its whole writer right, its closer token lent to each `Begin(true)` and given back). A `nil` error
gives the recorded keys (`bulkOk D Dt lk`, `Dt` the temporary database's committed data); on an error the
temporary data is unspecified. Either way the live read transaction is rolled back (its level token, or
`Rerr`), or was never begun (`R` back: the temporary `Begin(true)` comes first and its error returns at
once). The caller vouches that the live data's `key` entries fit a `Put` (`bulkFits`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.errors.StorageError

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragDefs
public import Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs go_etcd_io.etcd.server.v3.storage.backend bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `defragdbAndTrackLastKeys(odb, tmpdb, limit)`: see the file header. -/
abbrev backend.defragdbAndTrackLastKeys.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (odb tmpdb : Loc) (γo γt : BoltName) (limit : w64) (νt : Nat) (st : Bool) (Pd : bbolt.Data → Prop)
    (R Rerr : IProp GF) (Q : bbolt.Data → IProp GF),
  (∀ D, Pd D → bulkFits D) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBolt tmpdb γt ∗ boltWr γt 1 st ∗ boltCloser γt ∗ boltStateV γt 1 ∅ νt ∗
      R ∗
      ({{ R }} (App (Val (odb @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
        {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
            (⌜err = GoInterface.nil⌝ ∗ ∃ D : bbolt.Data, boltTx tx γo 1 (TxView.ro D) ∗ ⌜Pd D⌝ ∗ Q D) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ Rerr) }}) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.defragdbAndTrackLastKeys))
      (Val #odb)) (Val #tmpdb)) (Val #limit))
  {{ (lkm : Loc) (err : GoInterface), RET (PairV #lkm #err);
      ((levelTok γo.lvl ∗ (⌜err = GoInterface.nil⌝ ∨ ∃ D : bbolt.Data, Q D)) ∨ Rerr ∨ R) ∗ boltCloser γt ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (D Dt : bbolt.Data) (lks : GMap GoString GoSlice)
          (lk : GMap GoString GoString) (ν : Nat) (s : Bool),
          ⌜Pd D ∧ bulkOk D Dt lk ∧ ∀ n, lk.lookup n ≠ none → lks.lookup n ≠ none⌝ ∗
          lkm ↦$ lks ∗ ([∗map] n ↦ sl ∈ lks, ∃ b : GoString, ⌜lk.lookup n = some b⌝ ∗ sl ↦*□ b) ∗
          boltStateV γt 1 Dt ν ∗ boltWr γt 1 s ∗ Q D) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ ∃ (D' : bbolt.Data) (ν : Nat) (s : Bool),
          boltStateV γt 1 D' ν ∗ boltWr γt 1 s)) }}

end spec

end EtcdGrove
end Perennial
