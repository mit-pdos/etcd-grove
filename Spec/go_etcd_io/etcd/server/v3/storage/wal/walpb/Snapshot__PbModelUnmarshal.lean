/-
`(*walpb.Snapshot).PbModelUnmarshal(b)` (`proto.Unmarshal(b, m)` as the protobuf model runs it,
`pbmodel_gen.go`; #37 stage S3d): the snapshot reset, then `bs` decoded into it. It succeeds (a nil
error) iff `Wire.lean`'s decoder reads `bs` (`wsnapDecodeC bs = some c`), leaving the snapshot holding
exactly `c`, as the registered instance's decoded object (`pbSnapC`'s `decC`, `snapOwnC l c`: the set
cells persisted, the conf state owned at its content (`walCsOwnC`), the unknown fields of both levels as
the decoder leaves them, `ufWire`); otherwise it returns a fresh `*pbcodec.Error` (`&pbcodec.Error{Msg:
"cannot parse invalid wire-format data"}`, owned, as `walpb.Record`'s) and the snapshot is left in some
state, of which nothing is claimed. `b` is only read. (The registered decoder `snapDecode` is defined
as `wsnapDecodeC`'s model since 2026-12-03, `PbSnapshot.lean`.) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn
public import Net.GeneratedProof.models_lab.pbcodec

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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot) (b : GoSlice) (dq : DFrac)
    (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match wsnapDecodeC bs with
      | none => ∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)
      | some c => ⌜err = GoInterface.nil⌝ ∗ snapOwnC (GF := GF) l c }}

/-- **The same, the snapshot given back on failure** (`snapStructAny`, `pbSnapO`'s `anyC`; 2026-12-12, pbfrac):
what `PbOwnedOk` asks of a decode into an owned message. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.specOwned : Prop :=
  ∀ (l : Loc) (v : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot) (b : GoSlice) (dq : DFrac)
    (bs : List w8),
  {{ l ↦ v ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"PbModelUnmarshal")) (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match wsnapDecodeC bs with
      | none => snapStructAny (GF := GF) l ∗ ∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)
      | some c => ⌜err = GoInterface.nil⌝ ∗ snapOwnC (GF := GF) l c }}

end spec

end EtcdGrove
end Perennial
