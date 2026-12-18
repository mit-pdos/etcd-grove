/-
`b.finishDefrag(tmpdb, tdbp, dbp, now, size1, sizeInUse1)` (`backend.go:569`; #92 landing 2a, plain mode,
`notes/defrag-proof/plan.md`, "`finishDefrag`: the generation-indexed backend", steps 3-8): with the batch lock,
`b.mu`'s write lock and `readTx`'s held, and the backend's database out of the commit invariant (the swap case,
`swap_enter_inv`), it closes the live database, syncs and closes the temporary one, renames the temporary file
onto `dbp`, syncs the directory, opens `dbp` again (a new `*bolt.DB`, new bbolt names), stores it in `b.db`, begins
the new write and read transactions (`b.batchTx.tx`, `b.readTx.reset()`, `b.readTx.tx`), records the sizes, and
logs. Every error of the file system's calls but the directory's sync is refuted (`FsNoErrAll`; the renamed name
fits: `nameAtFQ`'s `PathFits`); the directory sync's error ends in `lg.Fatal` (an exit).

Pre, in plain mode, at the file extension's instances (with `FsNoErrAll`, the backend's):
- the backend (`isBackend`), its plain commit invariant (`cmtInv`), the fields `batchTx`, `readTx`, `bopts` and
  the options `bolt.Open` takes (`optsAtNoErr`, `o.ok`, a logger bbolt may call), the histogram `defragSec`
  (`defragHist`);
- the swap state `swap_enter_inv` leaves (the old generation `gd`: its history entry, bbolt's state whole at
  `Dc`, `dbRestS`; the batch lock's and `b.mu`'s quarters of `genCur` at `none`, the swapper's half of `swpTok`
  at `Dc`; the batch lock's quarter of the open flag);
- `b.db` whole at `gd.db`: `b.mu`'s guard's three quarters (`bmQ 1`) and the other quarter (the safe-range
  delete right's in `defragNonBlocking`; see the ledger, 2026-12-18, "`finishDefrag`");
- the path claim on `dbp` (`bPathQ γ.db dbp 1 J`, with `inoCur`'s other half);
- the temporary database, closed by no one else, its whole writer right, its committed data `Dc` (the copy's
  post), its file `it` at `tdbp` (`nameAtFQ`: the whole claim, the name fits), `tdbp`'s directory `dbp`'s;
- the transactions' fields as the keep-open stop left them (the batch transaction's field, the shared read
  transaction's buffer, buckets map, transaction (nil) and `WaitGroup` fields) and a thread token (the read
  transaction's `unsafeBegin`);
- the resume `Hres`: given the database at the new generation (`ownDBN db' γ.db nm' Dc`, a generation's pointer
  `bDB`, `isDB`), the write transaction `txw` and the read transaction `txr` begun on it at `Dc` and stored, and
  the shared read transaction's fields reset, `Q` (the keep-open stop's resume, `kpOut`, extended by the reset
  fields: what the caller's lock state is rebuilt from).
Post: `nil`, `Q`, the options back, `b.db` at the new generation `db'` (`b.mu`'s guard re-established: its three
quarters and its quarter of `genCur` at `db'`; the other quarter at `db'`), the open flag's quarter, the path claim
on `dbp` (now naming the renamed file), the free name `tdbp`, and the mark's swapper half at the new generation
(`swap_advance`'s, the mark sub-task's: `swap_enter_inv` took the swapper's half into the commit invariant). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Spec.go_etcd_io.bbolt.Api
public import Spec.go_etcd_io.bbolt.Options
public import Spec.go_etcd_io.bbolt.Logger
public import Perennial.Spec.time.Since

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The defragmentation's histogram** (`defragSec`, `metrics.go`; persistent): a fixed interface value whose
`Observe` returns. Not yet in the backend's package facts (`backendInit`), whose initializer allocates and
initializes it (`InitLinked.lean`): a premise until it is (ledger 2026-12-18, "`finishDefrag`"). -/
def defragHist : IProp GF :=
  iprop(∃ h : GoInterfaceOk, globalAddr defragSec ↦□ GoInterface.ok h ∗ histSpec h)

instance defragHist_persistent : Persistent (defragHist (GF := GF)) := by
  unfold defragHist; infer_instance

/-- `b.finishDefrag(tmpdb, tdbp, dbp, now, size1, sizeInUse1)`: see the file header. -/
abbrev backend.backend.finishDefrag.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)]
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (b t rt bo tmpdb tx0 : Loc) (dqo : DFrac) (o : bbolt.OptsM)
    (gd : Gen) (Dc : Data) (J it : Ino) (γt : bbolt.BoltName) (νt : Nat) (st : Bool)
    (tdbp dbp : GoString) (now : _root_.Perennial.time.Time) (size1 sizeInUse1 : w64)
    (R : RBuf) (cm : GoMap) (wg : Loc) (Q : IProp GF),
  o.ok → parentOf tdbp = parentOf dbp → tdbp ≠ dbp →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ cmtInv γ P W Pk ∗ defragHist ∗
      bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
      bF go!"bopts" b ↦□ bo ∗ bbolt.optsAtNoErr bo dqo o ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ bbolt.boltLogger o.logger) ∗
      -- the swap state (`swap_enter_inv`'s post)
      genAt γ.db gd.k gd ∗ dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpTok γ.db (1 : Qp).half Dc ∗ bbolt.boltState gd.names 1 Dc ∗ dbRestS γ.db gd ∗
      -- `b.db`, whole
      bF go!"db" b ↦{DFrac.own (bmQ 1)} gd.db ∗ bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} gd.db ∗
      -- the path claim
      bPathQ γ.db dbp 1 J ∗
      -- the temporary database and its file
      bbolt.isBolt tmpdb γt ∗ bbolt.boltIno γt it ∗ bbolt.boltCloser γt ∗ bbolt.boltWr γt 1 st ∗
      bbolt.boltStateV γt 1 Dc νt ∗ nameAtFQ tdbp 1 it ∗
      -- the transactions' fields, as the keep-open stop left them
      txFOf t ↦ tx0 ∗ ownRB (rbufOf (baseOf rt)) R ∗ rbktOf (baseOf rt) ↦ cm ∗
      rtxOf (baseOf rt) ↦ Loc.null ∗ rwgOf (baseOf rt) ↦ wg ∗ threadTok ∗
      -- the resume
      (∀ (db' : Loc) (nm' : DBNames) (txw txr : Loc) (cm' : GoMap) (wg' : Loc),
        ownDBN db' γ.db nm' Dc -∗ bDB γ db' -∗ txFOf t ↦ txw -∗ ownWTx txw nm' Dc Dc -∗ txDB txw nm' db' -∗
        rtxOf (baseOf rt) ↦ txr -∗ txLive txr nm' 1 (bbolt.TxView.ro Dc) -∗ rdRest nm' -∗ isDB db' nm' -∗
        ownRB (rbufOf (baseOf rt)) R.reset -∗ rbktOf (baseOf rt) ↦ cm' -∗ cm' ↦$ (∅ : GMap w64 Loc) -∗
        rwgOf (baseOf rt) ↦ wg' -∗ wg' ↦ (zero_val sync.WaitGroup) -∗ |={⊤}=> Q) }}
    (App (App (App (App (App (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"finishDefrag"))
      (Val #tmpdb)) (Val #tdbp)) (Val #dbp)) (Val #now)) (Val #size1)) (Val #sizeInUse1))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ Q ∗ bbolt.optsAtNoErr bo dqo o ∗
      dghostVar γ.opn (DFrac.own (1 : Qp).half.half) false ∗ bPathQ γ.db dbp 1 J ∗ fileFreeQ tdbp 1 ∗
      ∃ db' : Loc, bF go!"db" b ↦{DFrac.own (bmQ 1)} db' ∗ genCurAt γ.db (1 : Qp).half.half db' ∗
        bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} db' ∗
        ∃ (gd' : Gen) (m : Option Data), ⌜gd'.db = db'⌝ ∗ ghostVar γ.dmark (1 : Qp).half ((gd', m) : Gen × Option Data) }}

end spec

end EtcdGrove
end Perennial
