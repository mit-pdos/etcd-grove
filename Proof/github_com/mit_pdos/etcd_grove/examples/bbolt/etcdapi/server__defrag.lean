/-
Lean-first (no Rocq counterpart).

`server.defrag`: an **interim axiom** (see `server.defrag.wp_proof`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.server__defrag

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [package_sem' : net.Assumptions]
variable [eg : EtcdapiGS] [π : NetProtoGS] [σ : NetSlotGS]

/-- **INTERIM AXIOM** on this repository's own workload code (`examples/bbolt/etcdapi/server.go`'s
`server.defrag`, with its only callees `defragdb` and `syncDir`, which lie inside it: no specs or `Link`
entries of their own), not a trust boundary: it unblocks `server.serve` and `Server` (W3), and W5 retires
it by proving `server.defrag.spec` over bbolt's, os's and the server's laws. Reviewed as a per-function
axiom before it existed (coordinator-E, #88 7454673781, with the vocabulary it rests on: `srvXcl` in the
cell's `live` phase, `SrvInv.lean`; the directory's share and `PathFits (dir/db.tmp)` in `srvMu`,
`SrvDefs.lean`). Since 2026-12-06 (#88 7461462766) the directory's call permission is not in `srvMuR`
but in `keyInv` (`srvMu`'s `srvSnapAt`), borrowed whole by the writer and given back before `Unlock`;
re-reviewed non-author, survives (caveat R7).

**W5's obligations** (risks that do not make the axiom false, but that its proof must discharge; the
defrag draft's §3, `notes/bbolt-etcdapi-proof.md`):
- **R3**, the crash assumption: a crash between the rename and `syncDir` may find `db` naming either
  inode, both durable; `BoltCrashDb` must hold for the renamed `NoSync` copy (an example in the Linux
  file extension's semantics examples).
- **R4**, the durable non-crash `Close`: `Close` does not sync a `NoSync` database (`db.go:891`), so the copy's
  durability comes from `tmpdb.Sync()`: R4-A (#88 7467599688, 7467886194) gives `DB.Sync.spec` (the whole writer right
  `boltWr γ 1 s` to `boltWr γ 1 true`) and `Close` at `caller true` (`fileHoldsMDurC`).
- **R5**, the copy's data fits: `defragdb`'s `CreateBucketIfNotExists`/`Put` need every name and key
  non-empty within `MaxKeySize` and every value within `MaxValueSize`, a law from the log (every commit
  ran `opOk` operations).
- **R6**, borrowed slices: `tmpb.Put(k, v)` of slices into `odb`'s mmap, across `tmptx` commits.
- **R7**, `db.tmp` a directory: `Remove` of a directory needs that directory's claim
  (`os.Remove.specDirS`), so W5 needs a claim on what `db.tmp` holds, like `snapDirClaim`, or a fact that
  it is never a directory (ledger 2026-12-06, "R7").
(R1, the claim on `db.tmp` outside `s.mu`, is closed by `srvXcl`; R2, `PathFits (dir/db.tmp)`, is a
premise of `srvMu`, which `Server` must discharge: a statement question with Upamanyu.) -/
axiom server.defrag.wp_proof : server.defrag.spec (GF := GF) (hG := hG)

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
