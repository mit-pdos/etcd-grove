/-
`walMetaReadVarint(b, i)` (`walmetadata.go`, the etcd fork's `d60ae0595`): `protowire.ConsumeVarint` at
`b[i:]`, the WAL metadata codec's varint reader (#50 7294142029). Lean-first.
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

/-- **`walMetaReadVarint(b, i)` on a varint**: when the bytes from `i` on start with a varint
(`readVarint`, protowire's `ConsumeVarint`: at most ten bytes, the tenth 0 or 1) of value `v` followed
by `rest`, it returns `v` and the index of `rest` (`len(b) - len(rest)`), only reading `b`. Its panics
(a truncated or overflowing varint) are exactly `readVarint`'s `none`, which the premise excludes. Why
it is true of Go: byte `k` (`c`) adds `(c & 0x7f) << 7k` to `v`, which is below `2^(7k)`, so the `|` is
a `+` (`readVarintK`'s Horner form), until a byte below `0x80`; the tenth adds `c << 63`. -/
abbrev walMetaReadVarint.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (i : w64) (v : Nat) (rest : List w8),
  uint.nat i ≤ bs.length → Wire.readVarint (bs.drop (uint.nat i)) = some (v, rest) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ b ↦*{dq} bs }}
    (App (App (Val (@! walMetaReadVarint)) (Val #b)) (Val #i))
  {{ RET (PairV #(W64 v) #(W64 (bs.length - rest.length))); b ↦*{dq} bs }}

end spec

end EtcdGrove
end Perennial
