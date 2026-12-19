/-
`b.finishDefrag(tmpdb, tdbp, dbp, now, size1, sizeInUse1)` (`backend.go:569`; #92 landing 2a, plain mode,
`notes/defrag-proof/plan.md`, "`finishDefrag`: the generation-indexed backend", steps 3-8; #92 landing 2b-3 stage 3a,
either mode, ledger 2026-12-19 "landing 2b-3 stage 3a"): with the batch lock,
`b.mu`'s write lock and `readTx`'s held, and the backend's database out of the commit invariant (the swap case,
`swap_enter_inv`), it closes the live database, syncs and closes the temporary one, renames the temporary file
onto `dbp`, syncs the directory, opens `dbp` again (a new `*bolt.DB`, new bbolt names), stores it in `b.db`, begins
the new write and read transactions (`b.batchTx.tx`, `b.readTx.reset()`, `b.readTx.tx`), records the sizes, and
logs. Every error of the file system's calls but the directory's sync is refuted (`FsNoErrAll`; the renamed name
fits: `nameAtFQ`'s `PathFits`); the directory sync's error ends in `lg.Fatal` (an exit).

Pre, in the backend's mode `md`, at the file extension's instances (with `FsNoErrAll`, the backend's):
- the backend (`isBackend`), its commit invariant in its mode (`cmtInvMH`: plain, `cmtInv` and the plain quarter's
  invariant `inoInvP`, the rename moving all of `inoCur`; crash, the crash commit invariant `cmtInvKcH`), the fields
  `batchTx`, `readTx`, `bopts` and the options `bolt.Open` takes (`optsAtNoErrS` at the mode's sync index: crash mode's
  `Open` needs options that sync; `o.ok`, a logger bbolt may call) (the histogram `defragSec`: since 2a-bis B4 a
  package fact, `backendInit`);
- the swap state `swap_enter_invM` leaves (the old generation `gd`: its history entry, bbolt's half of the state at
  `Dc` and the mode's part, `swpHeld` (plain: the swapper's half of `swpTok` at `Dc` and bbolt's other half; crash:
  the swapper's half of the swap's data with the generation, `swpGen`, and half the record's token), `dbRestS`; the
  batch lock's and `b.mu`'s quarters of `genCur` at `none`; the batch lock's quarter of the open flag);
- `b.db` whole at `gd.db`: `b.mu`'s guard's three quarters (`bmQ 1`) and the other quarter (`defragMu`'s resource's,
  `defragRes`: landing 2a-bis, B1; the batch lock's and `b.mu`'s writer's quarters of `genCur` at `none` are, the
  latter, the guard's eighth and `defragRes`'s eighth, joined by the caller);
- the path claim on `dbp` by the mode (`dfPath`): plain, the whole claim (`bPathQ γ.db dbp 1 J`, with `inoCur`'s
  other half); crash, code's half, the permit `U` and the caller's hook (`dfHookK`, `DefragHook.lean`: its update at the
  rename onto `dbp`, which with the caller's `inoHold` exchanges the current file's quarters for the renamed file and
  gives the caller the old one, the settlement of that receipt at the durable name after directory sync, and
  the loan of its half of the claim to bbolt's crash `Open` that returns `U`);
- the temporary database, closed by no one else, its whole writer right, its committed data `Dc` (the copy's
  post), its file `it` at `tdbp` (`nameAtFQ`: the caller’s share with the active ticket, the name fits), `tdbp`'s directory `dbp`'s;
- the transactions' fields as the keep-open stop left them (the batch transaction's field, the shared read
  transaction's buffer, buckets map, transaction (nil) and `WaitGroup` fields) and a thread token (the read
  transaction's `unsafeBegin`);
- the resume `Hres`: given the database at the new generation (`ownDBN db' γ.db nm' Dc`, a generation's pointer
  `bDB`, `isDB`), the write transaction `txw` and the read transaction `txr` begun on it at `Dc` and stored, and
  the shared read transaction's fields reset, `Q` (the keep-open stop's resume, `kpOut`, extended by the reset
  fields: what the caller's lock state is rebuilt from).
Post: `nil`, `Q`, the options back, `b.db` at the new generation: `b.mu`'s whole guard (`bmGuard γ.db b 1`) and
`defragMu`'s resource (`defragRes`) re-established at it (2a-bis, B1; the mark is not the swap's since B2), the open
flag's quarter, the path claim on `dbp` (now naming the renamed file; `dfPathOut`: the mode's fraction and, in crash mode, the returned permit) and the
free name `tdbp`. In crash mode the old database is closed through the commit invariant's swapping case (`swap_closeK`),
the temporary one synced and closed durable, and the reopen hands bbolt's new record to the case (`swap_reopenK`,
`swap_liveK`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SwapLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RenStep
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragHook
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
`Observe` returns. Since 2a-bis B4 one of the backend's package facts (`backendInit`). -/
def defragHist : IProp GF :=
  iprop(∃ h : GoInterfaceOk, globalAddr defragSec ↦□ GoInterface.ok h ∗ histSpec h)

instance defragHist_persistent : Persistent (defragHist (GF := GF)) := by
  unfold defragHist; infer_instance

/-- `b.finishDefrag(tmpdb, tdbp, dbp, now, size1, sizeInUse1)`: see the file header. -/
abbrev backend.backend.finishDefrag.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [FsNoErrAll] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)]
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (Hk : Data → IProp GF) (md : BMode hlc GF) (U : IProp GF) (b t rt bo tmpdb tx0 : Loc) (dqo : DFrac) (o : bbolt.OptsM)
    (gd : Gen) (Dc : Data) (J it : Ino) (γt : bbolt.BoltName) (νt : Nat) (st : Bool)
    (tdbp dbp : GoString) (now : _root_.Perennial.time.Time) (size1 sizeInUse1 : w64)
    (R : RBuf) (cm : GoMap) (wg : Loc) (Q : IProp GF) (qn ql : Qp) (m : Option GName)
    (d bn : GoString) (hb h2 : NamesH),
  m.isSome = md.tagOf.isSome → tdbp = child d bn → NameOk bn →
  o.ok → parentOf tdbp = parentOf dbp → tdbp ≠ dbp → dbp = gd.names.path →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ cmtInvMH γ P W Pk Pkh Pr md Hk ∗
      bF go!"batchTx" b ↦□ t ∗ bF go!"readTx" b ↦□ rt ∗
      bF go!"bopts" b ↦□ bo ∗ bbolt.optsAtNoErrS bo dqo o md.tagOf.isSome ∗
      (⌜o.logger = GoInterface.nil⌝ ∨ bbolt.boltLogger o.logger) ∗
      -- the swap state (`swap_enter_invM`'s post)
      genAt γ.db gd.k gd ∗ dghostVar γ.opn (DFrac.own qn) false ∗
      genCur γ.db (1 : Qp).half.half none ∗ genCur γ.db (1 : Qp).half.half none ∗
      swpHeld γ md gd Dc ∗ bbolt.boltState gd.names (1 : Qp).half Dc ∗ dbRestS γ.db gd ∗
      -- (gap 6) the closer's half lent at the swap stop (`swap_enter_inv`), and its lend token
      dfLentTok γ ql ∗ bbolt.boltCloserQ gd.names (1 : Qp).half ∗
      -- `b.db`, whole
      bF go!"db" b ↦{DFrac.own (bmQ 1)} gd.db ∗ bF go!"db" b ↦{DFrac.own (1 : Qp).half.half} gd.db ∗
      -- the path claim, and in crash mode the caller's hook
      dfPath γ md dbp J U ∗
      -- the temporary database and its file
      bbolt.isBolt tmpdb γt ∗ bbolt.boltIno γt it ∗ bbolt.boltCloser γt ∗ bbolt.boltWr γt 1 st ∗
      bbolt.boltStateV γt 1 Dc νt ∗ nameAtFQ tdbp (tmpQ m) it ∗ tmpRest m J bn hb h2 ∗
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
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ Q ∗ bbolt.optsAtNoErrS bo dqo o md.tagOf.isSome ∗
      dghostVar γ.opn (DFrac.own qn) false ∗ dfPathOut γ md dbp J U ∗ fileFreeQ tdbp (tmpQ m) ∗
      (∃ h, tmpRest m J bn h h2) ∗
      bmGuard γ.db b 1 ∗ defragRes γ P b ∗ dghostVar γ.opn (DFrac.own ql) false }}

end spec

end EtcdGrove
end Perennial
