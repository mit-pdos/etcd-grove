/-
`Tx.Commit` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof:
`Proof/go_etcd_io/bbolt/Tx__Commit.lean` (unfinished until bbolt's invariants are designed).
-/
module

public import Proof.errors.StorageError
public import Spec.go_etcd_io.bbolt.Api
public import Spec.fmt.ErrorOk
public import Spec.go_etcd_io.bbolt.ApiCrash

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

/-- `tx.Commit()` of a write transaction begun at `D = T.base`, with contents `S = T.cur`: the commit point is
the meta page's write (under `metalock`), where the client's update is fired (`D'` is then `D`:
the transaction held `rwlock`). On success the data `S` is committed (synced unless `NoSync`). The update is versioned
(`boltStateV`: the committed txid): it gives the data back at the next version, so that a client can
tell the state one commit made from one several commits made (`commitAU_of_unversioned` converts an
update over `boltState`).
On an error the transaction is rolled back and closed either way, and the commit took effect or
not: it did when the meta page reached the file before the error (a failed `fdatasync` after
it; the fork's `2d39641` keeps the freed pages pending then), and the update was fired; else
`R` comes back (the update unfired) and the committed data is still `D`. (After a failed remap the
database has no mapping: every later `Begin` fails.) The view is a variable with `⌜T.rw⌝`
(round 2: a caller holds `boltTx tx γ 1 T` with `T` built by `setBkt`/`dropBkt`, not a literal).
Every outcome gives back the writer's share of the writer right, unsynced (`txWr`, `boltWrM γ q false m`, R4-A: `DB.Begin`
took it); (2026-12-17, ledger "bbolt's writer right gains a mapping-intact flag") a success of the whole right
(`q = 1`) gives it with its mapping flag set (`m`: the next `Begin(true)` cannot fail), since a failed remap
fails the commit. The transaction is closed either way (`txClosed`: a later `Rollback` of it returns
`ErrTxClosed`).
**A hidden reader slot** (round 2, review 1 finding 2): with `NoFreelistSync` (etcd's Linux
default) the rollback of a failed commit rebuilds the freelist with `db.freepages()`, which
opens a read transaction (`beginTx`: an `mmaplock` reader slot) and forks a goroutine. The
caller pays nothing: `isBolt` keeps one spare reader slot in `rwlock`'s resource, which only
the writer can reach (`Open.spec`'s thread bound leaves room for it). The forked goroutine's
token comes from the fork. That goroutine runs `recursivelyCheckBucket` over the committed tree,
and `freepages` panics on any report: `fileHolds`'s shape facts (exact branch keys, two-element
branches, sorted keys, no shared page, page types) are why it finds nothing (round 3). Splits
during the spill rest on `splitThresholdOk` (D17). The error post's "took effect or not" rests on
D22 (round 11): a meta write is one aligned OS page (`boltPageSize_eq_osPageSize`), which OsFs
writes all-or-nothing in-process, so after a failed `writeMeta` the page holds the old meta or the
whole new one, never a mix; the fork's `rollback` keeps the new one if it became current.
**Crash-aware updates** (K-8c, `ncAU`): with `nc = true` the update opens only given the
generation's `notCrashed` (a caller over a crash-aware invariant), which `Commit` holds at its
commit point; `nc = false` is the plain update.
**The synced mark** (B8 of `notes/bbolt-durability-core.md`, ledger 2026-12-04 "`Tx.Commit.spec` gives no
synced mark"): the update's commit is a family over the version it makes (`ncAUd`, `COMM Q' (ν + 1)`), and on
success the post holds the synced mark of that version (`boltSynced`: the commit's second `fdatasync`, the meta
page's, is done), with which `boltCrashRec_synced` drops the crash record's fallback: an acknowledged commit
survives a crash. A caller with a constant update takes `Q := fun _ => Q₀` and drops the mark.
**The pre-version's mark** (B8′, ledger 2026-12-06): the update's commit also hands over `boltSynced γ ν`, the
mark of the version the commit starts from (the writer holds `rwlock` from `Begin(true)` on, and at the commit
point `metalock`'s resource holds the committed version's mark: the fork's F1, `upamanyus/bbolt@9084601`). With it
a client applies `boltCrashHole_synced` before `boltCrashRec_putStep`, so its record's
fallback is the data before the commit even when an empty commit lands before the client uses the post's mark. A
caller that needs neither drops it (`commitAU_of_unversioned`).
**The resource-to-update form** (ledger 2026-12-06, #88 7457087572): the caller hands over a resource `R` and a wand
`R -∗` the update, and the uncommitted error arm gives back `R` itself, untouched (the wand is applied only at the
commit point, the meta write: every uncommitted error path, `grow`'s `EFBIG`, the page writes, "mmap too large",
`commitFreelist`'s allocation, decides before it). A caller that builds the update out of resources it needs back
(a lock's share) recovers them on a failed commit. The plain form, the update itself in the pre and back on the error
arm, is the instance `R :=` the update with the identity wand (`wand_refl`). -/
abbrev Tx.Commit.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : Nat → IProp GF) (R : IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗ R ∗ (R -∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q) }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗ txClosed tx ∗
      (∃ q m, txWr tx γ q ∗ boltWrM γ q false m ∗ ⌜err = GoInterface.nil → q = 1 → m = true⌝) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗
         ((∃ ν, Q ν) ∨ R))) }}

/-- Retain the error method for a caller that reports a storage failure. -/
abbrev Tx.Commit_fmt.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : Nat → IProp GF) (R : IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗ R ∗ (R -∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q) }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗ txClosed tx ∗
      (∃ q m, txWr tx γ q ∗ boltWrM γ q false m ∗ ⌜err = GoInterface.nil → q = 1 → m = true⌝) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err ∗
         ((∃ ν, Q ν) ∨ R))) }}

/-- Retain the concrete error cause for the RPC context checks. -/
abbrev Tx.Commit_storage.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : Nat → IProp GF) (R : IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗ R ∗ (R -∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltSynced γ ν ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q) }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗ txClosed tx ∗
      (∃ q m, txWr tx γ q ∗ boltWrM γ q false m ∗ ⌜err = GoInterface.nil → q = 1 → m = true⌝) ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗ storageErr err ∗
         ((∃ ν, Q ν) ∨ R))) }}

end spec

end bbolt
end EtcdGrove
end Perennial
