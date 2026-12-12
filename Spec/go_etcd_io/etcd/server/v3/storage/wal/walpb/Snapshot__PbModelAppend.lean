/-
`(*walpb.Snapshot).PbModelAppend(b, cached)` (the protobuf model's append method, `pbmodel_gen.go`; #37
stage S3d, 2026-12-03) on a frozen `*walpb.Snapshot` holding exactly `c` (`walSnapRoC`): appends `c`'s
encoding (`snapEnc c`: `Index`, `Term`, the conf state as a length-delimited record of its encoding, by
raft's `ConfState.PbModelAppend`, then the unknown fields) to `b` and returns it and `nil` (`b[0:N]`, or
`b`'s array owned again: `sliceKeep`). The conf state's length prefix is its `PbModelSize(cached)` and the
bytes it then appends must have that length (else a non-nil error): uncached the call succeeds; cached it
reads the conf state's size cache, which holds its size for a caller holding the snapshot's witness
(`snapFresh`, `fr`; 2026-12-03), so the call succeeds then too; cached without it, it may also fail, with a
non-nil error and nothing claimed of `b`. The size premise (`walSnapSize`) keeps the length prefix exact.
As raft's `SnapshotMetadata`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn
public import Net.Proof.models_lab.pbcodec.SliceKeep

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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (b : GoSlice) (bs : List w8) (cached fr : Bool),
  walSnapSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ walSnapRoC (GF := GF) l c ∗
      (if fr then snapFresh l c else True) ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice) (err : GoInterface), RET (PairV #b' #err);
      (⌜err = GoInterface.nil⌝ ∗ b' ↦* (bs ++ snapEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗
          sliceKeep w8 b b') ∨
        ⌜cached = true ∧ fr = false ∧ err ≠ GoInterface.nil⌝ }}

/-- **On an owned snapshot** (`snapOwnP`, its conf state owned too; 2026-12-12, pbfrac): uncached, or cached
with both caches fresh (`snapCachesFresh`), the encoding, never a size mismatch (uncached, the conf state's
size is recomputed; cached, its cache is its size). The snapshot comes back, its own cache untouched, its conf
state's unchanged when cached. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwned : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (sc csc : w32) (b : GoSlice) (bs : List w8) (cached : Bool),
  walSnapSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapOwnP (GF := GF) l c sc csc ∗
      ⌜cached = true → snapCachesFresh c sc csc⌝ ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      (∃ csc' : w32, snapOwnP l c sc csc' ∗ ⌜cached = true → csc' = csc⌝) ∗
      b' ↦* (bs ++ snapEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}


/-- **On an owned snapshot, its conf state pointer pinned** (`snapOwnPin … pc`, taken and given back at the
same `pc`; 2026-12-12, pinsnap, ledger 2026-12-12 G8): `specOwned` (its existential form, derived). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.specOwnedAt : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (sc csc : w32) (pc : Loc) (b : GoSlice) (bs : List w8) (cached : Bool),
  walSnapSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ snapOwnPin (GF := GF) l c sc csc pc ∗
      ⌜cached = true → snapCachesFresh c sc csc⌝ ∗ b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelAppend")) (Val #b)) (Val #cached))
  {{ (b' : GoSlice), RET (PairV #b' #(GoInterface.nil));
      (∃ csc' : w32, snapOwnPin l c sc csc' pc ∗ ⌜cached = true → csc' = csc⌝) ∗
      b' ↦* (bs ++ snapEnc c) ∗ ownSliceCap w8 b' (DFrac.own 1) ∗ sliceKeep w8 b b' }}

end spec

end EtcdGrove
end Perennial
