/-
**`pbutil.MustMarshalMessage(e)` of a WAL snapshot** (`SaveSnapshot`, S/wal.go:1145): the law the
WAL's proofs take as a hypothesis (W6 of `notes/wal-fsext-plan.md`: "the proofs will take the laws
(`MustMarshalMessage`, ...) as hypotheses"), its encoding the marshaller parameter's `Mr.encSnap`, in a fresh non-nil slice (protobuf-go's
`Marshal` returns a non-nil slice, empty or not: `MarshalPb.lean`).
`pbutil` is names-only (the main tree's spec, `Spec/go_etcd_io/etcd/pkg/v3/pbutil/MustMarshalMessage.lean`,
is over a registered protobuf type's content).

`walSnapAt Mr sp sm al cs` (`walpb/PbSnapshot.lean`) is a frozen `walpb.Snapshot` at a content `c` whose
encoding `snapEnc c` (protobuf-go's, `snapEncC_ok`) is `Mr.encSnap sm al`, so the law holds of the real
`MustMarshalMessage`: it is the main tree's generic spec at the registered `pbSnapC` (`pbSnapC_reg`;
`pbEncC pbSnapC c = snapEnc c`), plus protobuf-go's non-nil result (`Marshal` returns a non-nil slice,
empty or not), which the generic spec does not state (derived here from the encoding's non-emptiness, `Index` being set:
`snapEnc_ne_of_index`). The size premise is `proto.Marshal`'s (`maxAlloc`; ledger 2026-11-14,
"`MustMarshalMessage.specWalSnap`'s size premise"). Proved:
`Proof/go_etcd_io/etcd/pkg/v3/pbutil/MustMarshalMessageWalSnap.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import Proof.go_etcd_io.etcd.server.v3.storage.WalEncRecs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.DepsPkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnap (Mr : WalMarshal) : Prop :=
  ∀ (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool), (Mr.encSnap sm al).length < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ walSnapAt Mr sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #sp)))
  {{ (d : GoSlice), RET #d;
      ⌜d ≠ slice.nil⌝ ∗ d ↦* Mr.encSnap sm al ∗ ownSliceCap w8 d (DFrac.own 1) }}

/-- **Of an owned snapshot** (`walSnapOwnAt`; 2026-12-12, pbfrac, ledger 2026-12-12): the same encoding, the
snapshot given back owned (its caches changed: `proto.MarshalPbOwned`). -/
abbrev go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwned (Mr : WalMarshal) : Prop :=
  ∀ (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool), (Mr.encSnap sm al).length < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ walSnapOwnAt Mr sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #sp)))
  {{ (d : GoSlice), RET #d;
      ⌜d ≠ slice.nil⌝ ∗ d ↦* Mr.encSnap sm al ∗ ownSliceCap w8 d (DFrac.own 1) ∗
      walSnapOwnAt Mr sp sm al cs }}

/-- **On an owned snapshot, its conf state pointer pinned** (`walSnapOwnAtP Mr pc`; 2026-12-12, pinsnap, ledger
2026-12-12 G8): `specWalSnapOwned` (its existential form, derived). -/
abbrev go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage.specWalSnapOwnedAt (Mr : WalMarshal) : Prop :=
  ∀ (pc sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool), (Mr.encSnap sm al).length < 2 ^ 48 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ walSnapOwnAtP Mr pc sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty) #sp)))
  {{ (d : GoSlice), RET #d;
      ⌜d ≠ slice.nil⌝ ∗ d ↦* Mr.encSnap sm al ∗ ownSliceCap w8 d (DFrac.own 1) ∗
      walSnapOwnAtP Mr pc sp sm al cs }}

end spec

end EtcdGrove
end Perennial
