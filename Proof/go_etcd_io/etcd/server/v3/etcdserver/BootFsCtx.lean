/-
**`bootFs.fsCtx.law`: the program has the file extension's instances with `FsNoErrAll`** (#85, 2026-12-10;
`notes/specs-only/ledger.md`, the entry of that date). A premise of the interim bootstrap axiom's statement
`bootstrap.specDist` (until 2026-12-28 also of the retired `specOne` and `specUnserved`): its success arm's `bootOk` reaches
`backend.onFs`, `False` unless the program has the instances (`backend.theFs GF = some c`), and nothing in its
precondition says so (`wal.bootRes` gives the WAL area's `NoIoErr` only). The closed theorems discharge it from their
`etcdFsNoErr` (`backend.theFs_eq`). Defs tier. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors}

/-- **The program has the file-extension instances with `FsNoErrAll`**: the deployment's environment fact; the
top-level statements' `FsNoErrAll`. -/
abbrev bootFs.fsCtx.law : Prop := ∃ c, backend.theFs GF = some c

end law

end EtcdGrove
end Perennial
