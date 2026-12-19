/-
`catchUpDefrag(odb, tmpdb, lastKeys, limit)` (`backend.go:969`): the non-blocking defragmentation's
stop-the-world catch-up (defrag plan step 2, 2026-12-17; `notes/defrag-proof/plan.md`). It begins a read
transaction on the live database `odb` and a write transaction on the temporary one, and for every live
bucket copies into the temporary database either the entries above its recorded last key (a safe-range
bucket the bulk copy recorded) or all of its entries (committing and reopening the write transaction
every `limit` entries); it commits at the end.

Stated over bbolt's API: the live database is reached only through one `odb.Begin(false)`, a parameter
spec whose result `D` satisfies the caller's `Pd` (`defragNonBlocking` meets it with `BeginGlue`'s hook,
which knows the live data at the commit point), and the temporary database is owned (its committed data
`Dt`, its whole writer right, and its closer token, lent to each `Begin(true)` so that the reopen after a
successful commit cannot fail: `DB.Begin_storage.spec`'s mapping flag). If `catchUpOk D Dt lk` holds of every such `D`, a `nil` error means the temporary
database's committed data is `D`. On an error, the temporary database's data is unspecified (the caller
removes it). `ETCD_VERIFY` off: `verifyBulkCopyConsistency`'s check is not run. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.errors.StorageError

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragDefs
public import Proof.go_etcd_io.etcd.client.pkg.v3.verify.Env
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

/-- `catchUpDefrag(odb, tmpdb, lastKeys, limit)`: see the file header. `lks` is the map `lastKeys`
(a bucket name to the slice of its last copied key, `lk`'s bytes); `R` is what the live `Begin(false)`
takes, `Rerr` what it gives back on an error. -/
abbrev backend.catchUpDefrag.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (odb tmpdb lkm : Loc) (γo γt : BoltName) (lks : GMap GoString GoSlice) (lk : GMap GoString GoString)
    (limit : w64) (Dt : bbolt.Data) (νt : Nat) (st : Bool) (Pd : bbolt.Data → Prop)
    (R Rerr : IProp GF) (Q : bbolt.Data → IProp GF),
  (∀ D, Pd D → catchUpOk D Dt lk) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      lkm ↦$ lks ∗ ([∗map] n ↦ s ∈ lks, ∃ b : GoString, ⌜lk.lookup n = some b⌝ ∗ s ↦*□ b) ∗
      ⌜∀ n, lk.lookup n ≠ none → lks.lookup n ≠ none⌝ ∗
      isBolt tmpdb γt ∗ boltWr γt 1 st ∗ boltCloser γt ∗ boltStateV γt 1 Dt νt ∗
      R ∗
      ({{ R }} (App (Val (odb @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
        {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
            (⌜err = GoInterface.nil⌝ ∗ ∃ D : bbolt.Data, boltTx tx γo 1 (TxView.ro D) ∗ ⌜Pd D⌝ ∗ Q D) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ Rerr) }}) }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.catchUpDefrag))
      (Val #odb)) (Val #tmpdb)) (Val #lkm)) (Val #limit))
  {{ (err : GoInterface), RET #err;
      lkm ↦$ lks ∗ ((levelTok γo.lvl ∗ (⌜err = GoInterface.nil⌝ ∨ ∃ D : bbolt.Data, Q D)) ∨ Rerr) ∗ boltCloser γt ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (D : bbolt.Data) (ν : Nat),
          ⌜Pd D⌝ ∗ boltStateV γt 1 D ν ∗ boltWr γt 1 false ∗ Q D) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ ∃ (D' : bbolt.Data) (ν : Nat) (s : Bool),
          boltStateV γt 1 D' ν ∗ boltWr γt 1 s)) }}

end spec

end EtcdGrove
end Perennial
