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
* `srvSnap s` (persistent): the server's directory, a generation's invariant there, and its snapshot
  lock `s.snapMu`, whose resource (`snapRes`) is half of the claim on the name `snap` (absent or any
  file; the other half is the invariant's, `snapLive`), with the directory's path and a share of its
  call permission.
* `srvGenCtx g sn c` (persistent): generation `g`'s invariants (`srvCtx`, `logCtx`, `clkCtx`) and the
  facts of the open database `c` (`c.γ.ns = dbN`, the laws' premise; `boltSyncs`, `boltIno`, which
  `srvReset.law` took until H24 dropped its interim premise, 2026-12-06, and no law takes now).
* `srvShare s g sn c q`: what a reader of `s.mu` holds (the lock's fractional resource `srvMuR`, at
  `q`): the field `s.db` at `q`, the database it holds open as `c.γ` (`isBolt`), and the fraction
  `q / 2` of the generation's cell at `live c` (the lock holds half of the cell, `srvCtx` the other).
* `srvMu s g sn` (persistent): `s.mu` guards `srvMuR s g sn` (`isRWMutexGuard`), its reader tokens in
  a thread pool at level 0 (B10's levels: `s.mu` at 0, `db` at 1, a snapshot's `sdb` at 2), with the
  directory `s.dir`, OsFs's shared invariant and `PathFits (dir/db.tmp)` outside the guard and, inside
  (`srvMuR`, fractional), shares of the directory's path and call permission: what `server.defrag`'s
  path calls need. Defragmentation's exclusive part (`boltCloser`, the server's half of the claim on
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

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **`s.snapMu`'s resource**: half of the claim on the name `snap` of the directory `j` (the other
half is the generation's invariant's, `snapLive`), which holds no directory (absent, or any file: a
crash or a failed snapshot may leave one), the directory's path `dir` and a share of its call
permission. -/
def snapRes (R : Fs.Roots) (dir : GoString) (j : Fs.Ino) : IProp GF :=
  iprop(∃ (hs : Fs.NamesH) (dq : DFrac) (qc : Qp),
    Fs.osNames j (.only [snapName]) (DFrac.own (1 : Qp).half) hs ∗
    ⌜∀ J, hs.cur !! snapName ≠ some (.dir J)⌝ ∗
    Fs.osPathS R dir dq j ∗ Fs.osCallPerm (Fs.callKey R dir) qc)

/-- **The server `s`'s snapshot side** (persistent): its directory `s.dir` (read-only), OsFs's
invariants, a generation's invariant at the directory (whose half of the claim on `snap` the calls'
updates take), and the snapshot lock with its resource. -/
def srvSnap (s : Loc) : IProp GF :=
  iprop(∃ (dir : GoString) (j : Fs.Ino) (R : Fs.Roots), sDir s ↦□ dir ∗ Fs.osInv ∗ Fs.osSharedInv R ∗
    (∃ (g : Nat) (sn : SrvNames), srvCtx g sn ∗ ⌜sn.dir = j⌝) ∗
    sync.isMutex (sSnapMu s) (snapRes R dir j))

/-- **Generation `g`'s server context at the open database `c`** (persistent): the invariants the
laws open (`srvCtx`, `logCtx`, `clkCtx`), the database's namespace (`srvRead.law`'s and
`srvCommit.law`'s premise), its syncing and its file (no law's premise since 2026-12-06). -/
def srvGenCtx (g : Nat) (sn : SrvNames) (c : DbCfg) : IProp GF :=
  iprop(srvCtx g sn ∗ logCtx ∗ clkCtx ∗ ⌜c.γ.ns = dbN ∧ c.γ.lvl = 1⌝ ∗ bbolt.boltSyncs c.γ ∗
    bbolt.boltIno c.γ c.i)

/-- **A reader's share of the server `s`**, at `q` (see the file header): `s.db` at `q`, holding the
database open as `c.γ`, generation `g`'s context, and the fraction `q / 2` of its cell at `live c`. -/
def srvShare (s : Loc) (g : Nat) (sn : SrvNames) (c : DbCfg) (q : Qp) : IProp GF :=
  iprop(∃ db : Loc, sDb s ↦{DFrac.own q} db ∗ bbolt.isBolt db c.γ ∗ srvGenCtx g sn c ∗
    srvCell sn q.half (.live c))

/-- **What `s.mu` guards** (fractional): a reader's share, at some open database, and the share `q` of
the directory `dir`'s path (inode `sn.dir`, of the roots `R`) and `q * qc` of its call permission (what
`server.defrag`'s path calls need, at the whole `q = 1` under the write lock; #88 7454673781, (b)). -/
def srvMuR (s : Loc) (g : Nat) (sn : SrvNames) (R : Fs.Roots) (dir : GoString) (qc q : Qp) : IProp GF :=
  iprop(∃ c : DbCfg, srvShare s g sn c q ∗ Fs.osPathS R dir (DFrac.own q) sn.dir ∗
    Fs.osCallPerm (Fs.callKey R dir) (QpMul q qc))

/-- **The server `s`'s lock** (persistent; see the file header): `s.mu` guards `srvMuR s g sn R dir qc`,
its reader tokens in a thread pool at level 0, borrowed with a `levelTok 0`; the directory `s.dir`
(`dir`, read-only), OsFs's shared invariant at `R`, and `dir/db.tmp` fits (`PathFits`: then so do `dir`
and `dir/db`, its prefixes), which `server.defrag`'s path calls need (R2 of the defrag spec). -/
def srvMu (s : Loc) (g : Nat) (sn : SrvNames) : IProp GF :=
  iprop(∃ (R : Fs.Roots) (dir : GoString) (qc : Qp), sDir s ↦□ dir ∗ Fs.osSharedInv R ∗
    ⌜Fs.PathFits (Fs.child dir tmpName)⌝ ∗ sync.isRWMutexGuard (sMu s) (srvMuR s g sn R dir qc) ∗
    ∃ γp : GName, threadPool.isThreadPoolL srvMuN 0 γp (sync.ownRWMutex (sMu s) (srvMuR s g sn R dir qc)))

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
