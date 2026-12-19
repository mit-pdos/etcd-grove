/-
`DB.Sync` (bbolt): its spec in bbolt's API (R4-A, #88: texts 7467580662 and 7467879976, OK'd by coordinator-E in
7467599688 and 7467886194;
`notes/specs-only/ledger.md`, 2026-12-07). Proof: `Proof/go_etcd_io/bbolt/DB__Sync.lean`.
-/
module

public import Proof.errors.StorageError
public import Spec.go_etcd_io.bbolt.Api
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.fmt.ErrorOk

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`db.Sync()`** (`db.go:1301`): `fdatasync` of the file (`bolt_linux.go:8`), logged. The caller needs:
- the closer token, so no `Close` races it (`fdatasync` reads `db.file`);
- the whole writer right, so no writable transaction is live and the file's `OsMeta` and page bytes aren't lent to a
  writer.
Success sets the right's flag. An error witnesses `¬ FsNoErr` and clears the flag. This is SpecPlan's `DB.Sync`
with no concurrent writer (ledger 2026-12-07). -/
abbrev DB.Sync.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (db : Loc) (γ : BoltName) (s : Bool),
  {{ isBolt (GF := GF) db γ ∗ boltCloser γ ∗ boltWr γ 1 s }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Sync")) (Val #()))
  {{ (err : GoInterface), RET #err; boltCloser γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ boltWr γ 1 true) ∨
       (⌜err ≠ GoInterface.nil ∧ ¬ FsNoErr⌝ ∗ fmtErrorOk err ∗ boltWr γ 1 false)) }}

/-- Keep the fdatasync errno with its formatting evidence. -/
abbrev DB.Sync_storage.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (db : Loc) (γ : BoltName) (s : Bool),
  {{ isBolt (GF := GF) db γ ∗ boltCloser γ ∗ boltWr γ 1 s }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Sync")) (Val #()))
  {{ (err : GoInterface), RET #err; boltCloser γ ∗
      ((⌜err = GoInterface.nil⌝ ∗ boltWr γ 1 true) ∨
       (⌜err ≠ GoInterface.nil ∧ ¬ FsNoErr⌝ ∗ storageErr err ∗ boltWr γ 1 false)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
