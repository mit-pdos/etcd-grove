/-
`(*walpb.Snapshot).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d, 2026-12-03) on a frozen `*walpb.Snapshot` holding exactly `c` (`walSnapRoC`, its conf state frozen
too), its size cache in its `protobuf` invariant (`snapHidden`, raft's `pbMsg`, with the flag whose carrier
is the snapshot's frozen fields, its conf state's among them, `PbSnapshot.lean`): uncached, it returns `c`'s
size (`walSnapSize`, the length of `snapEnc c`: `Index`, `Term`, the conf state as a length-delimited
record of its size, by raft's `ConfState.PbModelSize` uncached too, the unknown fields), stores the cache
and leaves the snapshot fresh for good (`snapFresh`: its flag and its conf state's set to their sizes);
cached, it returns the cache minus one if the cache is above 0, else recomputes with the conf state's size
cached too. **A cached call needs the witness** (`cached = true → fr = true`): a recompute adds the conf
state's cached size, which may be stale for a conf state sized and then written before it was frozen, and
storing that sum would break the flag's claim (`notes/decisions.md`, "raft's `pbMsg` with a size-cache
flag"); no code calls it cached without one (the protobuf model's cached size is `PbFreshOk`'s, with the
witness). The size is claimed only below `2^63`. (Until 2026-12-03 the carrier was `False`, any `cached`
allowed, nothing claimed cached: ledger 2026-12-03.) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ walSnapRoC (GF := GF) l c ∗
      (if fr then snapFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜walSnapSize c < 2 ^ 63 → sint.Z n = walSnapSize c⌝ ∗
      (⌜cached = false ∧ walSnapSize c < 2 ^ 63⌝ -∗ snapFresh l c) }}

end spec

end EtcdGrove
end Perennial
