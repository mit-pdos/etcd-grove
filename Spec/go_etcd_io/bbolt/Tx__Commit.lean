/-
`Tx.Commit` (bbolt): its spec in bbolt's API (the frozen spec of 2026-11-03; the vocabulary in
`Spec/go_etcd_io/bbolt/Api.lean`, the decisions in `notes/bbolt-spec-decisions.md`). Proof:
`Proof/go_etcd_io/bbolt/Tx__Commit.lean` (unfinished until bbolt's invariants are designed).
-/
module

public import Spec.go_etcd_io.bbolt.Api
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
the update comes back unfired and the committed data is still `D`. (After a failed remap the
database has no mapping: every later `Begin` fails.) The view is a variable with `⌜T.rw⌝`
(round 2: a caller holds `boltTx tx γ 1 T` with `T` built by `setBkt`/`dropBkt`, not a literal).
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
commit point; `nc = false` is the plain update. -/
abbrev Tx.Commit.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗
      ncAU nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' }>)) Q }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗
      ((⌜err = GoInterface.nil⌝ ∗ Q) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗
         (Q ∨ ncAU nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
                <{ ⌜D' = T.base⌝ ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' }>)) Q))) }}

/-- **`tx.Commit()` with the synced mark** (B8 of `notes/bbolt-durability-core.md`, ledger
2026-12-04 "`Tx.Commit.spec` gives no synced mark"): `Tx.Commit.spec` with the update's commit a family
over the version it makes (`ncAUd`, `COMM Q' (ν + 1)`), and on success the synced mark of that version
(`boltSynced`: the commit's second `fdatasync`, the meta page's, is done), with which
`boltCrashRec_synced` drops the crash record's fallback: an acknowledged commit survives a crash.
`Tx.Commit.spec` is its instance at a constant `Q`, the mark dropped. -/
abbrev Tx.Commit.specV : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (tx : Loc) (γ : BoltName) (T : TxView)
    (Q : Nat → IProp GF),
  {{ boltTx (GF := GF) tx γ 1 T ∗ ⌜T.rw = true⌝ ∗
      ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ ⌜D' = T.base⌝ ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q }}
    (App (Val (tx @!! go.GoType.PointerType Tx.ty @!! go!"Commit")) (Val #()))
  {{ (err : GoInterface), RET #err; txDone tx ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ ν, Q ν ∗ boltSynced γ ν) ∨
       (⌜err ≠ GoInterface.nil⌝ ∗
         ((∃ ν, Q ν) ∨ ncAUd nc (fun Q' => iprop(AU <{ ∃∃ (D' : Data) (ν : Nat), boltStateV γ 1 D' ν }> @ ⊤ \ ↑γ.ns, ∅
                <{ ⌜D' = T.base⌝ ∗ boltStateV γ 1 T.cur (ν + 1), COMM Q' (ν + 1) }>)) Q))) }}

end spec

end bbolt
end EtcdGrove
end Perennial
