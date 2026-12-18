/-
`Open` (bbolt): its one spec (session S3f, the user's rule of one canonical spec per function;
`notes/bbolt-integration-plan.md`, Log, "S3f"; #88 B7′, 2026-12-05: the plain and the crash-mode open
merged into it, a case split on who holds the file, `OpenHold`, `ApiOpen.lean`). Its error case carries
the witness `¬ FsNoErr` (the file model returned an error that `NoIoErr`/`NoMapLockErr` exclude;
`Fs.fsNoErr_of` refutes it under those premises with full coverage) or the path's not fitting. Proof:
`Proof/go_etcd_io/bbolt/Open.lean` (`Open.wp_proof`, by cases on the holder over the two generic proofs).
-/
module

public import Spec.go_etcd_io.bbolt.ApiS
public import Spec.go_etcd_io.bbolt.Options
public import Spec.go_etcd_io.bbolt.Logger
public import Spec.os.OpenFileS
public import GooseLang.Ext.Fs.FsNoErr
public import Spec.go_etcd_io.bbolt.ApiCrash
public import Spec.go_etcd_io.bbolt.ApiOpen

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **`bolt.Open(d/b, mode, opts)`, its one spec** (#88 B7′, approved by coordinator-E, #88 7447663077;
one canonical spec per function: it replaces both the plain `Open.spec` and the crash-mode `Open.spec` (crash mode)).
The database the file at `b` holds, open, or an error of the environment; a case split on **who holds the
file** while `Open` runs (`hd : OpenHold`, `Spec/go_etcd_io/bbolt/ApiOpen.lean`):
- Common to both: the directory `d`'s shared path (`osPathS R d dq j`) and a call permission, given back;
  options under which the specs hold (`OptsM.ok`) and a logger bbolt may call. On success the handle
  `isBolt db γ` in the caller's namespace (`γ.ns = N`, disjoint from OsFs's `osN`), the file's inode
  (`boltIno γ i`, `crIno b h oc i`: the file the name held, or the one `os.OpenFile` created, outcome `oc`),
  and `openGot`; on an error, when the name held no directory, `¬ FsNoErr ∨ ¬ PathFits (child d b)` (a step of the file model failed in a
  way `NoIoErr`/`NoMapLockErr` exclude, `Fs.fsNoErr_of`; or the path does not fit, wal-fsfix 2026-11-20).
  (2026-12-18, #92 landing 2a) The database's name records the path it was opened at (`γ.path = d/b`),
  which `DB.Path` returns (`DB.Path.spec`).
  The bounds the owner needs (`notes/bounds-plan.md`, B1): fewer than `2 ^ 30 - 1` live threads
  (`mmaplock` admits `2 ^ 30 - 1` readers: a slot for each read transaction, lent for the reader's
  level-`l` token, and the writer's spare for `freepages`' read transaction), and a receipt bound of at
  most `2 ^ 63` (the committed txids stay below it, and `Commit` takes a counted step before it writes the
  next one, so that does too). The caller picks the database's readers' level `l` (`γ.lvl = l`): a read
  transaction lends `levelTok l` (B10, #88), so a goroutine can hold read transactions of databases at
  different levels, and other levels' tokens, at once.
- **`caller sy`** (the plain open, S3f, over the shared mode of the tree): the whole claim on the name
  (`osNames j (.only [b]) 1 h`) and `nameHolds h b D` (a mappable file holding `D` at `b`, `fileHoldsM`:
  at most `maxMapSize` bytes, else `mmap` fails with "mmap too large"; or nothing, `D = ∅`, and `Open`
  creates the file), or a directory at `b` (`os.OpenFile` with `O_CREATE` fails on it with no effect,
  `EISDIR`: then only the error, the claim given back unchanged), or a path `d/b` that does not fit
  (`¬ PathFits (child d b)`: `os.OpenFile` fails with no effect, then only the error; #88 option (e)), the claim coming back as the open left it (`crOut`, `Spec/os/OpenFileS.lean`); options
  under which `Open` has no error of its own (`optsAtNoErrS`: no `Timeout`, so a `flock` conflict is
  retried; `NoFreelistSync`, so no write transaction is committed; an `InitialMmapSize` `mmapSize`
  accepts), and at the sync index `sy` (KC-15) `NoSync`/`NoGrowSync` off. On success all of the committed
  data `boltState γ 1 D`, the path's fitting (`openFits`: `PathFits (child d b)`), the closer token `boltCloser γ` (`DB.Close` consumes it) and, when `sy`,
  `boltSyncs γ` (`Open` stores both fields from the options, never written again). On an error the file
  is lost to the caller (`init` may have written part of it).
- **`inv qo r Q`** (crash mode, W6, the dual of `DB.Close.spec` at `inv`): the file lives in the caller's own
  invariant, so that a crash finds it, and `Open` reaches it through the caller's atomic update (mask
  `boltAuMaskC N`, as `Tx.Commit`'s, less OsFs's namespaces): the invariant's share `r` of the claim on `b`
  and the file as a crash leaves it (`openFileC`: at a file `i`, `fileHoldsMDurCI i D`, a settled database
  or, at `D = ∅`, one a crash in `init` left partly written, B7; at an absent name, nothing and `D = ∅`).
  The commit point is `Open`'s first use of an existing file, right after `os.OpenFile`, or, at an absent
  name, `os.OpenFile`'s create (B7); it gives back bbolt's crash record of the new database `γ` at `(D, D)`
  (`boltCrashRec`: half of the committed data and the file in bbolt's crash invariant) with the
  invariant's share of the claim as the outcome left it, so a crash before it finds the file, one after it
  the record (C-I1's `dbCrash`). The options sync (`optsAtSyncs`: `NoSync` and `NoGrowSync` off, so
  the post gives `boltSyncs γ`, as the caller's at `sy = true`; #88 7448226247). `FsNoErr` is a premise (every crash-mode caller has
  it, its records living under `onFs`; without it `Open` could not commit, and, the file being the
  caller's, could not run without committing), and `b` is no directory. On success half of the committed
  data (`boltState γ ½ D`; the record holds the other half), the closer token, `boltSyncs γ` and the
  update's `Q γ i`.
  - (B4-R (C1′), folded 2026-12-06) The update is an `osAUnc` at `boltAuMaskC N` (`openHold`): each opening
    receives the generation's `notCrashed` and gives it back at once, so that a caller's update can open an
    invariant whose crash branch only `notCrashed` excludes (the restart's lent rows, `srvFilesLent`). `Open`
    opens it at each of `os.OpenFile`'s attempts (`os.OpenFile.specCreateSnc`) and at the commit.
  - The caller's part `qo` of the claim (`osCrOwn`, `osCrSplit`, `osCrOutO`: `os.OpenFile.specCreateS`'s own
    split): `none` (B4-R N1, 2026-12-05): the whole claim is the update's (`r = 1`), lent to `os.OpenFile`
    one step at a time and given back at the commit, so a caller keeping the name in a crash slot never
    holds it outside; the caller supplies only the log's lower bound `osLogLb h.next` (persistent: open the
    update with the token, `osNames_next`, abort), and the name must already hold a file. `some q` (B7): the caller keeps
    `q` outside (`q + r = 1`) and the name may be absent. The name must hold a file when the caller keeps
    nothing because `os.OpenFile` retries an attempt that created the file and returned `EINTR`, reopening
    whatever `b` names then: at an absent name the update commits at the create, after which `Open` holds
    no claim, so another thread of the caller could unlink `b` and the retry would create and open a second
    file, other than the record's (the N1-with-absent-name form was withdrawn for this, #88 B7′).
  - On success no name is promised durable: `Open` never syncs the directory, and its `fdatasync` of a new
    file does not commit the file's creation (fsync(2); until 2026-12-09 `openDur` said it did). A client
    that needs the name durable syncs the directory itself (etcdapi's `Server`).
  - On an error the claim's part `qo` as some outcome left it (`os.OpenFile`'s error arm does not exclude a
    create); `¬ FsNoErr` is refuted by the premise. -/
abbrev Open.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (hd : OpenHold GF) (N : Namespace) (l : Nat) (R : Roots) (d b : GoString)
    (dq : DFrac) (j : Ino) (qc : Qp) (h : NamesH) (mode : w32) (opts : Loc) (dqo : DFrac) (o : OptsM)
    (D : Data),
  NameOk b → mode &&& W32 0o600 = W32 0o600 → openPrem hd h b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ osInv ∗ ⌜↑N ## ↑osN⌝ ∗
      osSharedInv R ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗ openHold hd N d j b h D ∗
      openOpts hd opts dqo o ∗ ⌜o.ok⌝ ∗ (⌜o.logger = GoInterface.nil⌝ ∨ boltLogger o.logger) }}
    (App (App (App (Val (@! go_etcd_io.bbolt.Open)) (Val #(child d b))) (Val #mode)) (Val #opts))
  {{ (db : Loc) (err : GoInterface), RET (PairV #db #err); openOpts hd opts dqo o ∗
      osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      (∃ oc : Option (Nat × Nat × Ino), openOut hd j b h oc ∗
        ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : BoltName) (i : Ino),
            ⌜γ.ns = N ∧ γ.lvl = l ∧ crIno b h oc i ∧ openFits hd (child d b) ∧ γ.path = child d b⌝ ∗
            isBolt db γ ∗ boltIno γ i ∗ openGot hd γ i D) ∨
         ⌜err ≠ GoInterface.nil ∧
           ((∀ J, h.cur !! b ≠ some (.dir J)) → ¬ FsNoErr ∨ ¬ PathFits (child d b))⌝)) }}

end spec

end bbolt
end EtcdGrove
end Perennial
