/-
Lean-first (no Rocq counterpart).

# etcdapi: the server's spec vocabulary (2026-12-06, W3b–e of `notes/bbolt-etcdapi-proof.md`, "W3b–e texts")

A defs module: the predicates the spec texts of `server.go`'s functions are written in (definitions
only: no law, no proof). Over `SrvInv.lean` (the generation's invariant and its laws) and
`Proto.lean` (the conversation protocol).

* `opFits o`: what bbolt's writes need of an operation beyond `opOk` (a created bucket's name, a
  put's key and entry within bbolt's limits). **Not in the protocol yet**: `opOk` (W2, `Proto.lean`)
  does not bound lengths, so a request `reqsOk` admits a key over `MaxKeySize`, whose `Put` fails and
  the server panics; the checker never sends one (its names are one letter, its keys one or two, its
  values at most `maxVal`). The note's "W3b–e texts" asks for `opFits` in `reqsOk`.
* `keyInv sn R dir γs`: the directory's whole call permission (an `rmdir` under it needs it whole), lent to
  a snapshot (under `s.snapMu`, with a reader's token `srvRd`) or to the writer (with `srvShare 1`'s half of
  the key token `sn.key`), never to both (#88 7460783217, 7460858457; the lock order: H46's log).
* `srvSnapAt s sn R dir j γs`, `srvSnap s` (persistent): the server's directory, its key invariant and its
  snapshot lock `s.snapMu`, whose resource (`snapRes`) is the claim on the name `snap` (absent or any
  node; `J`'s claim if it holds a directory `J`), with the directory's path and `γs`'s half.
* `srvRd s sn r`: a reader's token, the share `r` of the key token with the snapshot context: what
  `server.runOp` and `server.snapshot` take, lent from `srvShare` by the holders of the read lock.
* `srvGenCtx g sn c` (persistent): generation `g`'s invariants (`srvCtx`, `logCtx`, `clkCtx`) and the
  facts of the open database `c` (`c.γ.ns = dbN`, the laws' premise; `boltSyncs`, `boltIno`, which
  `srvReset.law` took until H24 dropped its interim premise, 2026-12-06, and no law takes now).
* `srvShare s g sn c q`: what a reader of `s.mu` holds (the lock's fractional resource `srvMuR`, at
  `q`): the field `s.db` at `q`, the database it holds open as `c.γ` (`isBolt`), the fraction
  `q / 2` of the generation's cell at `live c` (the lock holds half of the cell, `srvCtx` the other), and
  the fraction `q / 2` of its key token with the snapshot context (the lock holds half, `keyInv` the other).
* `srvMu s g sn` (persistent): `s.mu` guards `srvMuR s g sn` (`isRWMutexGuard`), its reader tokens in
  a thread pool at level 0 (B10's levels: `s.mu` at 0, `db` at 1, a snapshot's `sdb` at 2), with the
  directory `s.dir` and OsFs's shared invariant outside the guard and, inside
  (`srvMuR`, fractional), shares of the directory's path; outside, the snapshot context, whose key invariant
  lends the call permission to the writer: what `server.defrag`'s path calls need. Defragmentation's exclusive part (`boltCloser`, the server's half of the claim on
  `db`, the claim on `db.tmp`) is `srvXcl`, in the cell's `live` phase (`SrvInv.lean`), which only the
  holder of the whole cell (the write lock's half and the invariant's) can take (#88 7454673781).
* `convS c k rs ans`: the server's end of the conversation `k` on the accepted connection `c`: the
  requests `rs` read (a lower bound of the checker's list), the answers `ans` written (their
  authority, each `ansOk`), the read deadline's token.
* `acceptedS c a`: an accepted connection at the address `a`, before its first read (the acceptor's
  end, fresh, its deadline unset).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvInv
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto
public import Perennial.Proof.sync.RWMutexGuard
public import Perennial.Proof.ThreadPool

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode Net
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The server's fields -/

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `s.dir`. -/
abbrev sDir (s : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server go!"dir" s
/-- `s.mu`. -/
abbrev sMu (s : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server go!"mu" s
/-- `s.db`. -/
abbrev sDb (s : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server go!"db" s
/-- `s.snapMu`. -/
abbrev sSnapMu (s : Loc) : Loc :=
  structFieldRef github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server go!"snapMu" s

end addrs

/-! ## Operations within bbolt's limits -/

section pure
variable [GooseExts]

-- `opFits` is defined in `Proto.lean` (folded into `opOk`, reviewer OK #88 7451779258).

end pure

/-! ## The server's resources -/

/-- The namespace of `s.mu`'s reader-token pool. -/
def srvMuN : Namespace := etcdapiN.@"srvmu"

/-- The namespace of the directory's key invariant (`keyInv`). -/
def keyN : Namespace := etcdapiN.@"key"

/-- A fraction as a countable code (its numerator and denominator), for the ghost variable that records
the snapshot's deposited reader token in `keyInv`. -/
def qpCode (r : Qp) : Nat × Nat := (r.val.num.toNat, r.val.den)

theorem qpCode_inj {r r' : Qp} (h : qpCode r = qpCode r') : r = r' := by
  unfold qpCode at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hn : r.val.num = r'.val.num := by
    have p1 : 0 ≤ r.val.num := Rat.num_nonneg.mpr (Rat.le_of_lt r.2)
    have p2 : 0 ≤ r'.val.num := Rat.num_nonneg.mpr (Rat.le_of_lt r'.2)
    omega
  exact Subtype.ext (Rat.ext hn h2)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **The directory's key invariant**: where the whole call permission of `dir`'s key lives (an `rmdir`
under `dir` needs it whole, `os.Remove.specDirS`). Free: the permission, the key token's half at `false`,
`γs`'s half at `none`. Borrowed by a **writer** (holding `s.mu`'s `srvShare 1`, the key token's other half):
the token is `true` (both halves), which no reader's `false` share agrees with. Borrowed by a **snapshot**
(holding `snapRes`'s half of `γs` and a reader's share `r` of the token, `srvRd`): `γs` records `qpCode r`
and the invariant holds the snapshot's share, so the writer's half and the invariant's cannot both be whole.
Each borrower puts the permission back (the lock order: H46's log, `notes/specs-only/ledger.md`). -/
def keyInv (sn : SrvNames) (R : Fs.Roots) (dir : GoString) (γs : GName) : IProp GF :=
  inv keyN iprop(
    (Fs.osCallPerm (Fs.callKey R dir) 1 ∗ ghostVar sn.key (1 : Qp).half false ∗
      ghostVar γs (1 : Qp).half (none : Option (Nat × Nat))) ∨
    (ghostVar sn.key (1 : Qp).half true ∗ ghostVar γs (1 : Qp).half (none : Option (Nat × Nat))) ∨
    (∃ r : Qp, ghostVar sn.key (1 : Qp).half false ∗ ghostVar sn.key r false ∗
      ghostVar γs (1 : Qp).half (some (qpCode r))))

/-- **`s.snapMu`'s resource**: the claim on the name `snap` of the directory `j` (absent, or any node: a
crash or a failed snapshot may leave a file; with `J`'s claim if it holds a directory `J`), the directory's
path `dir`, and `γs`'s half at `none` (the snapshot's side of `keyInv`). -/
def snapRes (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName) : IProp GF :=
  iprop(∃ (hs : Fs.NamesH) (qd : Qp), Fs.osNames j (.only [snapName]) (DFrac.own 1) hs ∗ snapDirClaim hs ∗
    Fs.osPathS R dir (DFrac.own qd) j ∗ ghostVar γs (1 : Qp).half (none : Option (Nat × Nat)))

/-- **The server `s`'s snapshot context at generation `sn`** (persistent): its directory `s.dir`
(read-only), OsFs's invariants, the directory's key invariant, and the snapshot lock with its resource. -/
def srvSnapAt (s : Loc) (sn : SrvNames) (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName) :
    IProp GF :=
  iprop(sDir s ↦□ dir ∗ Fs.osInv ∗ Fs.osSharedInv R ∗ keyInv sn R dir γs ∗
    (∃ γm, sync.isMutex γm (sSnapMu s) (snapRes R dir j γs)))

/-- **The server `s`'s snapshot side** (persistent): its snapshot context, at some generation. -/
def srvSnap (s : Loc) : IProp GF :=
  iprop(∃ (sn : SrvNames) (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName),
    srvSnapAt s sn R dir j γs)

/-- **A reader's token** (`server.runOp`'s and `server.snapshot`'s, lent by the holders of `s.mu`'s read
lock from their `srvShare`): the share `r` of generation `sn`'s key token at `false`, with the server's
snapshot context. -/
def srvRd (s : Loc) (sn : SrvNames) (r : Qp) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName), srvSnapAt s sn R dir j γs ∗
    ghostVar sn.key r false)

/-- **Generation `g`'s server context at the open database `c`** (persistent): the invariants the
laws open (`srvCtx`, `logCtx`, `clkCtx`), the database's namespace (`srvRead.law`'s and
`srvCommit.law`'s premise), its syncing and its file (no law's premise since 2026-12-06). -/
def srvGenCtx (g : Nat) (sn : SrvNames) (c : DbCfg) : IProp GF :=
  iprop(srvCtx g sn ∗ logCtx ∗ clkCtx ∗ ⌜c.γ.ns = dbN ∧ c.γ.lvl = 1⌝ ∗ bbolt.boltSyncs c.γ ∗
    bbolt.boltIno c.γ c.i)

/-- **A reader's share of the server `s`**, at `q` (see the file header): `s.db` at `q`, holding the
database open as `c.γ`, generation `g`'s context, the fraction `q / 2` of its cell at `live c`, and the
fraction `q / 2` of its key token at `false` with the server's snapshot context (what it lends `runOp` as
`srvRd`). -/
def srvShare (s : Loc) (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) : IProp GF :=
  iprop(∃ db : Loc, sDb s ↦{DFrac.own q} db ∗ bbolt.isBolt db c.γ ∗ srvGenCtx g sn c ∗
    srvCell sn q.half (.live c) ∗ ghostVar sn.key q.half false ∗
    ∃ (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName), srvSnapAt s sn R dir j γs)

/-- **What `s.mu` guards** (fractional): a reader's share, at some open database, and the share `q` of
the directory `dir`'s path (inode `sn.dir`, of the roots `R`). The directory's call permission is not here
but in `keyInv` (in `srvMu`), which the writer borrows with `srvShare 1`'s half of the key token
(`server.defrag`'s path calls; #88 7454673781, (b); 7460783217). -/
def srvMuR (s : Loc) (g : Nat) (sn : SrvNames) (R : Fs.Roots) (dir : GoString) (q : Qp) : IProp GF :=
  iprop(∃ c : DbCfg, srvShare s g sn c q ∗ Fs.osPathS R dir (DFrac.own q) sn.dir)

/-- **The server `s`'s lock** (persistent; see the file header): `s.mu` guards `srvMuR s g sn R dir`,
its reader tokens in a thread pool at level 0, borrowed with a `levelTok 0`; the directory `s.dir`
(`dir`, read-only), OsFs's shared invariant at `R`, and the server's snapshot context at `R`, `dir` (its
key invariant, where the writer borrows the call permission). No length bound on `dir`: `server.defrag`
learns that `dir/db.tmp` fits (and so its prefixes `dir/db` and `dir`) from `bolt.Open(db.tmp)`'s success,
and answers `codeErr` when it does not (#88 option (e), change 3). -/
def srvMu (s : Loc) (g : Nat) (sn : SrvNames) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) (γs : GName), sDir s ↦□ dir ∗ Fs.osSharedInv R ∗
    sync.isRWMutexGuard (sMu s) (srvMuR s g sn R dir) ∗
    (∃ γp : GName, threadPool.isThreadPoolL srvMuN 0 γp (sync.ownRWMutex (sMu s) (srvMuR s g sn R dir))) ∗
    srvSnapAt s sn R dir j γs)

/-- **The server's end of the conversation `k`** on `c` (see the file header): the end `true` of the
connection `cn` to the address `a` (which speaks the protocol), registered with the key `k`; the
requests `rs` read (`reqs`' lower bound; their frames are what the end read), the answers `ans`
written (their authority, each `ansOk`; their frames are what the end wrote); the read deadline's
token. -/
def convS (c : GoInterface) (k : ConvNames) (rs : List Req) (ans : List Ans) : IProp GF :=
  iprop(∃ (cn : Nat) (a : GoString) (γs : SlotNames) (b : Bool),
    net.isConn c cn true a ∗ etcdapiAddr a ∗ depSlotOf (Gg := hG.goose_globalGS) cn γs k ∗
    monoListLbOwn k.reqs rs ∗ monoListAuthOwn (A := Ans) k.anss 1 ans ∗
    ([∗list] i ↦ x ∈ ans, ansOk k i x) ∗
    connEnd (Gg := hG.goose_globalGS) cn true ansP reqP (frames (ans.map encAns))
      (frames (rs.map encReq)) ∗
    rdlTok (Gg := hG.goose_globalGS) cn true b)

/-- **An accepted connection** `c` at the address `a`, before its first read: the acceptor's end,
nothing written or read, fresh (its slot not claimed), its read deadline unset. -/
def acceptedS (c : GoInterface) (a : GoString) : IProp GF :=
  iprop(∃ cn : Nat, net.isConn c cn true a ∗
    connEnd (Gg := hG.goose_globalGS) cn true ansP reqP [] [] ∗
    connFresh (Gg := hG.goose_globalGS) cn true ∗ rdlTok (Gg := hG.goose_globalGS) cn true false)

instance keyInv_persistent sn R dir γs : Persistent (keyInv (GF := GF) sn R dir γs) := by
  unfold keyInv; infer_instance
instance srvSnapAt_persistent s sn R dir j γs : Persistent (srvSnapAt (GF := GF) s sn R dir j γs) := by
  unfold srvSnapAt; infer_instance
instance srvSnap_persistent s : Persistent (srvSnap (GF := GF) s) := by
  unfold srvSnap; infer_instance
instance srvGenCtx_persistent g sn c : Persistent (srvGenCtx (GF := GF) g sn c) := by
  unfold srvGenCtx; infer_instance
instance srvMu_persistent s g sn : Persistent (srvMu (GF := GF) s g sn) := by
  unfold srvMu; infer_instance

end defs

end bbolt_etcdapi
end EtcdGrove
end Perennial
