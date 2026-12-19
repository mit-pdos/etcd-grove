/-
`DB.Begin` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof:
`Proof/go_etcd_io/bbolt/DB__Begin.lean` (unfinished until bbolt's invariants are designed).
-/
module

public import Spec.go_etcd_io.bbolt.Api
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Proof.errors.StorageError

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
/- Every bbolt spec is stated over OsFs's semantics (round 11, D22: the default `osFs_semantics`,
whose `pwrite` within one aligned OS page is all-or-nothing): the binder `∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]` at
the head of each triple (a section variable is dropped from a definition that does not use it),
and in the signature of each vocabulary predicate, so that every statement carries it (checked
with `#check`). -/
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- `db.Begin(writable)`, from any goroutine.
- **Read** (`writable = false`): the caller lends its level-`γ.lvl` token (`levelTok γ.lvl`,
  the transaction's reader slot of `mmaplock`, held until `Rollback` gives it back) and a read update; at the linearization
  point (the meta copy under `metalock`) the snapshot `D` at version `ν` is the committed data, and
  the update is fired there (a family over `(D, ν)`): the transaction reads `D` for its whole life
  (`TxView.ro D`), whatever commits after; and `ν` is synced (`boltSynced γ ν`: the commit that made
  it finished its meta's `fdatasync`), so with `boltCrashRec_synced` what the reader read survives a
  crash.
- **Write**: blocks until no other write transaction is live (`rwlock`), then begins at the
  committed `D`; no update is needed, since the committed data stays `D` while the transaction
  is live (`boltTx_base`: the client learns `D` from its `boltState`). The caller hands over a share of the writer right
  (`boltWrM γ q s m`, R4-A), which the writer holds (`txWr tx γ q`) and its `Commit`/`Rollback` give back unsynced.
  The caller may lend its closer token (`cl`), given back.
- **Error** (the database closed, or its mapping lost after a failed remap): no transaction (`tx`
  nil), an error `fmt` formats (an `errors.New` one: session S3f folded `DB.Begin_err.spec` in);
  the token and the update come back, or the writer's share at its flag (these exits touch no file),
  its mapping flag unset. (2026-12-17, ledger "bbolt's writer right gains a mapping-intact flag") A
  writer holding the whole right with its mapping flag set (`q = 1`, `m`) and the closer token (`cl`:
  the database open) gets no error.
The transaction is a fresh `*Tx` of `db` (`txDB`).
**Crash-aware updates** (K-9, `ncAUd`): with `nc = true` the read update opens only given the
generation's `notCrashed` (a caller over a crash-aware invariant), which `Begin` holds at the meta
copy; `nc = false` is the plain update.
**The reader's synced view** (B9 of `notes/bbolt-durability-core.md`, ledger 2026-12-04 "`DB.Begin.spec`'s
read update gives no durability of the version read"): true of the fork's bbolt because of its F1 fix
`upamanyus/bbolt@9084601` (`writeMeta` holds `metalock` across the meta's `fdatasync`, so no reader copies a
meta whose sync is not done: `issues/bbolt-reader-sees-unsynced-commit.md`); upstream bbolt, without it, does
not satisfy this spec. A caller with an unversioned update takes `Q (D, _) := Q₀ D`
(`readAU_of_unversioned`) and drops the mark. -/
abbrev DB.Begin.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (w : Bool)
    (Q : Data × Nat → IProp GF) (q : Qp) (s m cl : Bool),
  {{ isBolt (GF := GF) db γ ∗
      (if w then iprop(boltWrM γ q s m ∗ (if cl then boltCloser γ else emp)) else iprop(levelTok γ.lvl ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q)) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ txDB tx γ db ∗ ∃ D : Data,
        (if w then iprop(boltTx tx γ 1 (TxView.wr D) ∗ txWr tx γ q ∗ (if cl then boltCloser γ else emp))
         else iprop(boltTx tx γ 1 (TxView.ro D) ∗ ∃ ν, Q (D, ν) ∗ boltSynced γ ν))) ∨
      (⌜err ≠ GoInterface.nil ∧ tx = null⌝ ∗ fmtErrorOk err ∗
        (if w then iprop(boltWr γ q s ∗ (if cl then boltCloser γ else emp) ∗
          ⌜q = 1 → m = true → cl = true → False⌝) else iprop(levelTok γ.lvl ∗
          ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
            <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q))) }}

/-- Keep the errorString cause for a caller that converts the error at its API. -/
abbrev DB.Begin_storage.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (w : Bool)
    (Q : Data × Nat → IProp GF) (q : Qp) (s m cl : Bool),
  {{ isBolt (GF := GF) db γ ∗
      (if w then iprop(boltWrM γ q s m ∗ (if cl then boltCloser γ else emp)) else iprop(levelTok γ.lvl ∗
        ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q)) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"Begin")) (Val #w))
  {{ (tx : Loc) (err : GoInterface), RET (PairV #tx #err);
      (⌜err = GoInterface.nil⌝ ∗ txDB tx γ db ∗ ∃ D : Data,
        (if w then iprop(boltTx tx γ 1 (TxView.wr D) ∗ txWr tx γ q ∗ (if cl then boltCloser γ else emp))
         else iprop(boltTx tx γ 1 (TxView.ro D) ∗ ∃ ν, Q (D, ν) ∗ boltSynced γ ν))) ∨
      (⌜err ≠ GoInterface.nil ∧ tx = null⌝ ∗ storageErr err ∗
        (if w then iprop(boltWr γ q s ∗ (if cl then boltCloser γ else emp) ∗
          ⌜q = 1 → m = true → cl = true → False⌝) else iprop(levelTok γ.lvl ∗
          ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
            <{ boltStateV γ q D ν, COMM Q' (D, ν) }>)) Q))) }}

end spec

end bbolt
end EtcdGrove
end Perennial
