/-
`defragdb(odb, tmpdb, limit)` (`backend.go:805`): the blocking defragmentation's copy (landing 2a,
`notes/defrag-proof/plan.md`). It begins a write transaction on the temporary database and a read
transaction on the live one, creates every bucket of the live data in the temporary database and puts
each of its entries there (committing and reopening the write transaction every `limit` entries), and
commits.

Stated as `backend.defragdbAndTrackLastKeys.spec`, over bbolt's API: the live database is reached only
through one `odb.Begin(false)`, a parameter spec whose result `D` satisfies the caller's `Pd`; the
temporary database is owned (empty, its whole writer right, its closer token lent to each `Begin(true)`
and given back). A `nil` error gives the temporary database's committed data equal to `D`; on an error
it is unspecified. Either way the live read transaction is rolled back (its level token, or `Rerr`), or
was never begun (`R` back: the temporary `Begin(true)` comes first and its error returns at once). No
premise on the live data (2026-12-18: its bucket names fit `CreateBucketIfNotExists` by bbolt's
`boltTx_names`; a `Put` error is a returned error, the loans given back by bbolt's loan law). Lean-first
(no Rocq counterpart).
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

/-- `defragdb(odb, tmpdb, limit)`: see the file header. -/
abbrev backend.defragdb.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (odb tmpdb : Loc) (γo γt : BoltName) (limit : w64) (νt : Nat) (st : Bool) (Pd : bbolt.Data → Prop)
    (R Rerr : IProp GF) (Q : bbolt.Data → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBolt tmpdb γt ∗ boltWr γt 1 st ∗ boltCloser γt ∗ boltStateV γt 1 ∅ νt ∗
      R ∗
      ({{ R }} (App (Val (odb @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Begin")) (Val #false))
        {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
            (⌜err = GoInterface.nil⌝ ∗ ∃ D : bbolt.Data, boltTx tx γo 1 (TxView.ro D) ∗ ⌜Pd D⌝ ∗ Q D) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ Rerr) }}) }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.defragdb))
      (Val #odb)) (Val #tmpdb)) (Val #limit))
  {{ (err : GoInterface), RET #err;
      ((levelTok γo.lvl ∗ (⌜err = GoInterface.nil⌝ ∨ ∃ D : bbolt.Data, Q D)) ∨ Rerr ∨ R) ∗ boltCloser γt ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (D : bbolt.Data) (ν : Nat),
          ⌜Pd D⌝ ∗ boltStateV γt 1 D ν ∗ boltWr γt 1 false ∗ Q D) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗ ∃ (D' : bbolt.Data) (ν : Nat) (s : Bool),
          boltStateV γt 1 D' ν ∗ boltWr γt 1 s)) }}

end spec

end EtcdGrove
end Perennial
