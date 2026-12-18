/-
`kvHasher.Hash` (`hash.go:92-94`). (prove-etcdint3, 2026-11-21: proved over `hash/crc32`'s digest;
until then the trust boundary.)-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvCompact
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.HashDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- `h.Hash()` of a hasher `newKVHasher` made (`kvHasherOk`: a zero one's nil `hash` panics;
audit B4b, 2026-10-18) returns some `KeyValueHash`, the hasher kept. -/
abbrev mvcc.kvHasher.Hash.spec : Prop :=
  ∀ (hp : Loc) (h : kvHasher) (bs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗ hp ↦ h ∗
      mvcc.kvHasherAt h bs }}
    (App (Val (hp @!! go.GoType.PointerType kvHasher.ty @!! go!"Hash")) (Val #()))
  {{ (r : KeyValueHash), RET #r; hp ↦ h ∗ mvcc.kvHasherAt h bs ∗
      ⌜r.Hash' = _root_.Perennial.hash.crc32.crc32c 0#32 ((go!"key" : List w8) ++ bs) ∧
        r.CompactRevision' = h.compactRevision' ∧ r.Revision' = h.revision'⌝ }}

end spec

end EtcdGrove
end Perennial
