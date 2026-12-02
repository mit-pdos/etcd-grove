/-
`walMetaAppendVarint(b, v)` (`walmetadata.go`, the etcd fork's `d60ae0595`): `protowire.AppendVarint`, the
WAL metadata codec's varint writer (#50 7294142029). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalRecs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`walMetaAppendVarint(b, v)`**: `b` with `v`'s minimal varint (`varintEnc`) appended, in `b`'s array or
a new one (`append`). Why it is true of Go: while `x ≥ 0x80` the loop appends `x`'s low seven bits with
the continuation bit and shifts `x` right by seven, then appends the last byte: `varintEnc`'s recursion. -/
abbrev walMetaAppendVarint.spec : Prop :=
  ∀ (b : GoSlice) (vs : List w8) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      b ↦* vs ∗ ownSliceCap w8 b (DFrac.own 1) }}
    (App (App (Val (@! walMetaAppendVarint)) (Val #b)) (Val #v))
  {{ (b' : GoSlice), RET #b'; b' ↦* (vs ++ varintEnc (uint.nat v)) ∗ ownSliceCap w8 b' (DFrac.own 1) }}

end spec

end EtcdGrove
end Perennial
