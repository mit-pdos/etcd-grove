/-
The ghost names and namespaces of a database and of its transactions (U0a of
`notes/bbolt-proof-plan.md`; design §3.1, §3.7, §3.13).

`BoltName.gs` holds the database's ghost names by position (`bnsOf` reads them, with defaults
past the end); `mkGs` builds the list `Open` returns. bbolt's invariants live under the client's
namespace `γ.ns`.

The `Inv/` modules do not import `Spec/go_etcd_io/bbolt/Api.lean`, which imports them to seal its
predicates: they take a name's two parts, the decoded names `B : BNs` (`bnsOf γ.gs γ.lvl`) and the
namespace `N` (`γ.ns`), in place of a `BoltName` (U0a deviation, `notes/bbolt-proof-plan.md`).
-/
module

public import Spec.go_etcd_io.bbolt.Data
public import Perennial.Proof.ProofPrelude
public import Perennial.GooseLang.Countable
public import Perennial.Proof.internal.sync.Base
public import Proof.sync.MutexNames

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt


open Iris

/-- The ghost names of the crash invariant's client resource (W3 of `plans/bbolt-crash-plan.md`;
`Inv/BFile.lean`'s `bR`): the version (`cv`, a `ghostVar` of `Data × Nat`: half in `bR`, half in the
committed data's `crashPart`), the history (`hs`, a `ghostMap Nat Data`, its elements persistent:
`histE`) and the synced mark (`sy`, a mono `Nat`: `syncedE`). -/
structure CsG where
  cv : GName
  hs : GName
  sy : GName
  deriving Inhabited, DecidableEq

instance CsG.countable : Pos.Countable CsG :=
  countableOfLeftInverse (fun g : CsG => (g.cv, g.hs, g.sy)) (fun p => ⟨p.1, p.2.1, p.2.2⟩)
    (fun _ => rfl)


/-- **The decoded ghost names of a database** (design §3.1; the shares are the design's):
- `st`: `ghostVar Data`, the committed data (½ client, ¼ `metaR`, ¼ `rwR`/the writer);
- `bq`: `ghostVar Unit` at `q`, `boltState`'s validity (client only);
- `cur`: `ghostVar CommitSt` (½ `metaR`, ¼ `pagesInv`, ¼ `rwR`/the writer);
- `fl`: `ghostVar FLPg` (½ `pagesInv`, ½ `rwR`/the writer);
- `rds`: `ghostMap Nat RdInfo`, the registered readers (auth `pagesInv`);
- `fltx`: `ghostMap Nat w64`, the readers' txids (auth `metaR`, fragments deposited);
- `mtok`: `ghostVar Unit`, `mmaplock`'s token (`Pm q` holds `q`);
- `map`: `ghostVar MapSt` (½ `rwR`/the writer, ¼ `Pm`, ¼ `pagesInv`);
- `out`: `ghostVar Bool`, the meta cells' lending (½ `pagesInv`, ½ `rwR`/the writer);
- `mlk`: `ghostVar Unit`, whole in `metaR`, deposited by a meta-cell borrower;
- `wv`: `ghostVar (Option View)`, the writer's borrowed view (½ `pagesInv`, ½ the writer);
- `txs`: `ghostMap Loc TxReg`, the transactions (auth `txsInv`);
- `dbl`: `ghostVar Loc`, discarded: the database's location;
- `cls`: `ghostVar Bool`, closed (½ `rwR`, ¼ `metaR`, ¼ `pagesInv`'s `slotsOs`: `Close` takes the
  store slots' bytes, session bbolt-inv);
- `t0`: `ghostMap Unit (Nat × Ino)`, a discarded fragment: the opened file's txid (the receipts'
  base) and inode (`boltIno`, session bbolt-inv);
- `pool`: the reader pool's name (round 4, N5);
- `mln`: `ghostVar Unit`, the meta cells' loan token (`metaLend`: home, or with the writer, while
  `pagesInv` holds it; the reader borrowing the meta cells holds it, U3 finding 10);
- `byt`: `ghostVar (GMap Nat (List w8))`, the store slots' bytes (½ `pagesInv`, the other ½ in
  `pagesInv` while mapped, handed out by `store_gather` and back by `store_carve`, U3 finding 11);
- `fpb`: `ghostVar (GMap Nat (List w8))`, the bytes of the synced freelist page the live writer
  freed (½ `pagesInv`; the other ½ there too, or with the writer from `Commit`'s free of the page,
  `store_free_fl`, to its publish or rollback; batch 40B, `fbInv`);
- `opn`: `dghostVar Bool`, the opening (batch 41): `false` at 1 with `Open` until after
  `loadFreelist`, then `true`, discarded (persistent, in `isBoltCoreP`);
- `spr`: `ghostVar Bool`, the spare reader pair in use (batch 41: ½ beside the spare pair or with
  its reader, ½ in `metaR`);
- `nf`: `dghostVar Bool`, the file given up (session bbolt-inv; the API's `boltNoFile` until session S3g): `false` at 1 in the
  writer side's junk clause while no mapping leaked; `true`, discarded, once a mapping leaked or
  `DB.Close` closed the database without giving the file back (`closedR`);
- `clo`: `ghostVar Unit`, the closer token (session S3f, `boltCloser`): whole with the client from
  `Open` until a `Close`, which deposits it in `closedR`; so the holder knows the database open;
- `cn`: `dghostVar (Option CsG)`, discarded: the crash invariant's client names (`cnReg`, W3 of
  `plans/bbolt-crash-plan.md`): `none` outside crash mode; what the committed data's crash part
  (`crashPart`) is relative to;
- `wr`: `FracAuth Nat`, the writer slot's count (R4-A, `boltWr`): the authority in the slot
  (`wrSlot`), the fragments `◯F{q} k` with the clients (`boltWr γ q s`, `k = 0` when synced) or, for
  a live writer's share, in the slot;
- `wtk`: `ghostVar Unit`, the writer token: whole in `rwlock`'s resource while the writer side is
  idle, in the slot while a writer holds it or the database is closed;
- `wq`: `ghostVar Qp`, the live writer's share (½ the slot, ½ `beginRWTx` until it registers the
  transaction, then whole in the slot);
- `wm`: `FracAuth Nat`, the writer slot's count of failed remaps (2026-12-17, defrag plan step 2:
  `boltWrM`'s mapping flag `m`): the authority in the slot, `0` only while the mapping is intact (the
  writer side's `ms ≠ none`), the fragments `◯F{q} l` beside `wr`'s (`l = 0` when `m`);
- `rwl`: `rwlock`'s names (`sync.isMutex B.rwl`, `sync.ownMutex B.rwl`; four entries of the list,
  allocated with the others, `sync.mutexFresh`, and the mutex initialized at them, `sync.init_Mutex_at`,
  2026-12-15).

Not a name: `lvl`, the readers' level (B10, #88: `BoltName.lvl`, which `Open` takes from its
caller): the pool lends a reader slot for a `levelTok lvl` (`isThreadPoolL`). -/
structure BNs where
  st : GName
  bq : GName
  cur : GName
  fl : GName
  rds : GName
  fltx : GName
  mtok : GName
  map : GName
  out : GName
  mlk : GName
  wv : GName
  txs : GName
  dbl : GName
  cls : GName
  t0 : GName
  pool : GName
  mln : GName
  byt : GName
  fpb : GName
  opn : GName
  spr : GName
  nf : GName
  clo : GName
  cn : GName
  wr : GName
  wtk : GName
  wq : GName
  wm : GName
  rwl : internal.sync.LockNames
  lvl : Nat
  deriving Inhabited

/-- The names of a `BoltName`'s list `gs` (`γ.gs`), by position, with its readers' level `l`
(`γ.lvl`). -/
def bnsOf (gs : List GName) (l : Nat) : BNs :=
  ⟨gs.getD 0 default, gs.getD 1 default, gs.getD 2 default, gs.getD 3 default,
   gs.getD 4 default, gs.getD 5 default, gs.getD 6 default, gs.getD 7 default,
   gs.getD 8 default, gs.getD 9 default, gs.getD 10 default, gs.getD 11 default,
   gs.getD 12 default, gs.getD 13 default, gs.getD 14 default, gs.getD 15 default,
   gs.getD 16 default, gs.getD 17 default, gs.getD 18 default, gs.getD 19 default,
   gs.getD 20 default, gs.getD 21 default, gs.getD 22 default, gs.getD 23 default,
   gs.getD 24 default, gs.getD 25 default, gs.getD 26 default, gs.getD 27 default,
   ⟨gs.getD 28 default, gs.getD 29 default, gs.getD 30 default, gs.getD 31 default⟩, l⟩

/-- The list of names `Open` returns (`⟨mkGs B, N, B.lvl, path⟩` is the database's `BoltName`). -/
def mkGs (B : BNs) : List GName :=
  [B.st, B.bq, B.cur, B.fl, B.rds, B.fltx, B.mtok, B.map, B.out, B.mlk, B.wv, B.txs, B.dbl,
    B.cls, B.t0, B.pool, B.mln, B.byt, B.fpb, B.opn, B.spr, B.nf, B.clo, B.cn, B.wr, B.wtk, B.wq,
    B.wm, B.rwl.lk, B.rwl.wk, B.rwl.tr, B.rwl.sema]

/-- `bnsOf`'s level is its argument. -/
@[simp] theorem bnsOf_lvl (gs : List GName) (l : Nat) : (bnsOf gs l).lvl = l := rfl

theorem bnsOf_mkGs (B : BNs) : bnsOf (mkGs B) B.lvl = B := rfl

/-! ## Namespaces (under the client's `N = γ.ns`) -/

/-- The page store's invariant (`pagesInv`). -/
def pagesN (N : Namespace) : Namespace := N .@ "pages"
/-- The transactions' invariant (`txsInv`). -/
def txsN (N : Namespace) : Namespace := N .@ "txs"
/-- The reader pool. -/
def poolN (N : Namespace) : Namespace := N .@ "pool"
/-- The writer slot (R4-A, `wrSlot`). -/
def wrN (N : Namespace) : Namespace := N .@ "wr"

/-! ## Transactions -/

/-- The ghost names of a transaction (§3.7, §3.13):
- `v`: `ghostVar` of its agreed view and private state, at `q`;
- `ex`: `ghostVar Unit` at `q`, the exclusive part checked out;
- `bk`: `ghostMap Loc (GoString × Nat)`, the writer's handles (auth fractional in `boltTx`);
- `rbk`: `ghostMap Loc RHandle`, the reader's handles (auth in `txsInv`);
- `nl`: `ghostMap Loc (Loc × Nat)`, the writer's node-location registry (persistent
  fragments, N3);
- `done`: `ghostVar Bool`, the transaction is closed (½ `txsInv`, ½ the exclusive part);
- `pg`: `ghostMap Nat Unit`, the writer's page tokens (`txShape`, `Inv/Shape.lean`);
- `vw`: `ghostMap Loc View`, discarded fragments: the transaction's view at each base it had
  (`viewOf`, what `txBytes` and `boltCur` are relative to);
- `mg`: `dghostVar Unit`, a reader's `managed` token (`mgOwn`, B2 `DB.View`): a discarded share
  plus owned shares, the owned part never whole together with the discarded one;
- `loan`: `ghostMap Nat LoanX`, the writer's loan ledger (R6, `Inv/LoanDefs.lean`). -/
structure TxNames where
  v : GName
  ex : GName
  bk : GName
  rbk : GName
  nl : GName
  done : GName
  pg : GName
  vw : GName
  mg : GName
  /-- (R6) The writer's loan ledger (`ghostMap Nat LoanX`, `Inv/LoanDefs.lean`): auth fractional
  in the writer's state while live, whole in its done entry after; a reader's is unused. -/
  loan : GName := default
  deriving Inhabited, DecidableEq

instance TxNames.countable : Pos.Countable TxNames :=
  countableOfLeftInverse (fun n => (n.v, n.ex, n.bk, n.rbk, n.nl, n.done, n.pg, n.vw, n.mg, n.loan))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
      p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)

/-- Where a read transaction's (`mmaplock`, `statlock`) reader-token pair comes from (round 4,
N5): lent by the pool for a `levelTok B.lvl`, or the writer side's spare pair (`freepages`). -/
inductive PairSrc where
  | loan
  | spare
  deriving Inhabited, DecidableEq

instance PairSrc.countable : Pos.Countable PairSrc :=
  countableOfLeftInverse (fun s => match s with | .loan => true | .spare => false)
    (fun b => if b then .loan else .spare) (fun s => by cases s <;> rfl)

/-- A registered transaction: its database, names, kind and pair source (`spare` for
writers), and (R4-A) a writer's share `wq` of the writer slot (`txWr`; `1` for readers). -/
structure TxReg where
  db : Loc
  n : TxNames
  rw : Bool
  src : PairSrc
  wq : Qp

instance TxReg.inhabited : Inhabited TxReg := ⟨⟨default, default, default, default, 1⟩⟩

instance TxReg.countable : Pos.Countable TxReg :=
  countableOfLeftInverse (fun r => (r.db, r.n, r.rw, r.src, r.wq))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩) (fun _ => rfl)

end bbolt
end EtcdGrove
end Perennial
