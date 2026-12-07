/- Lean-first (no Rocq counterpart).

`s.defrag(limit)`: etcd's blocking defragmentation (W3e; a per-function **axiom** from W3e, a
trust change reviewed before it existed, coordinator-E #88 7454673781, until W5 proved it, 2026-12-07). With `s.mu` write-locked (it takes
the lock itself: `srvMu`'s guard, `RWMutex.wp_Lock_guard`'s `srvMuR … 1`), it removes `dir/db.tmp`, opens
it with etcd's options but `NoSync`, copies the database into it (`defragdb`, reading `db` at level 1),
and then closes `db`, syncs and closes the copy, renames it over `dir/db`, syncs the directory and reopens
`db` (`s.db` the new database, at level 1). A failure before `db` is closed (among them `dir/db.tmp` not fitting:
`bolt.Open` fails there with no effect) answers `codeErr` and leaves everything as it was; after it, every failure
panics, which `FsNoErr` and the `PathFits` of `dir/db.tmp` that `Open`'s success gives make unreachable (#88 option
(e): no length bound on `dir` in `srvMu`). No event: the log and the data are unchanged (`srvCtx`'s phase is `live`
again, at a new database `c'` holding `stEnd evs`); the caller has no `lp` token to spend, and the
checker's defragmentation is a known operation with no event. A crash in the middle finds `srvCtx` in
`live`, `lent` or `closed` (or `opening`), each of which `srvCrash.law` covers. The caller lends
`levelTok 1` (`odb`'s read transaction: `db` is opened at level 1, `srvGenCtx`). The bounds are
instance premises, as in `Server.spec` (`Open`'s).

What defrag uses lies behind `srvMu`: the lock's whole resource `srvMuR … 1` (`s.db`, the cell's lock
half at `live c`, the key token's half `ghostVar sn.key ½ false`, the directory's path at `R`, `dir`);
the directory's **whole** call permission, which the writer borrows from `keyInv` (`srvMu`'s
`srvSnapAt`, at the same `R`, `dir`: its key half rules out a snapshot holding it) and gives back before
`Unlock`; and, with the invariant's half of the cell, the `live` phase's `srvXcl` (`boltCloser`, the
server's half of the claim on `db`, the claim on `db.tmp` and `tmpDirClaim`). `srvMu`'s `srvSnapAt` also gives `s.dir`'s
points-to and `osInv`; `srvSnap` stays in the pre but defrag needs nothing of it (it never takes
`s.snapMu`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- See the file header. -/
abbrev server.defrag.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ThreadBoundLe GF (2 ^ 30 - 1)]
    [ReceiptBoundLe GF (2 ^ 63)] (s : Loc) (g : Nat) (sn : SrvNames) (limit : w64),
  Fs.FsNoErr →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi ∗
      srvMu s g sn ∗ srvSnap s ∗ levelTok 1 }}
    (App (Val (s @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server.ty @!!
      go!"defrag")) (Val #limit))
  {{ (code : w8), RET #code; levelTok 1 ∗ ⌜code = cOK ∨ code = cErr⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
