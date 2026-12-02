/-
`walMetaSkipFixed(b, i, size)` (`walmetadata.go`, the etcd fork's `d60ae0595`): skipping a fixed-size
value in the WAL metadata codec's reader (#50 7294142029). Lean-first.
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

/-- **`walMetaSkipFixed(b, i, size)`** with `size` bytes left from `i`: `i + size`. Its panic (fewer bytes
left) is excluded by the premise. -/
abbrev walMetaSkipFixed.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (i size : w64),
  uint.nat i + uint.nat size ≤ bs.length →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ b ↦*{dq} bs }}
    (App (App (App (Val (@! walMetaSkipFixed)) (Val #b)) (Val #i)) (Val #size))
  {{ RET #(i + size); b ↦*{dq} bs }}

end spec

end EtcdGrove
end Perennial
