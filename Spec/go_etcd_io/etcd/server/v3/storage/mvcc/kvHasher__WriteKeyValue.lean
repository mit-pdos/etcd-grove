/-
`kvHasher.WriteKeyValue` (`hash.go:60-90`). (prove-etcdint3, 2026-11-21: proved over `hash/crc32`'s
digest; until then the trust boundary.)-/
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

/-- `h.WriteKeyValue(k, v)` on a hasher `newKVHasher` made (`kvHasherOk`; its points-to) whose
`keep` map is the one read (at a fraction, given back; 2026-11-21: the premise `h.keep' = keep`, which
the proof needs, the map read being `h.keep`), of a key of the `key` bucket (`bucketKeyOk`:
`BytesToBucketKey` panics on any other): the hasher's digest changes (`kvHasherOk` again; the value
`h` is unchanged), the key and value are read. (The two premises since audit B4b, 2026-10-18: a zero
hasher's nil `hash` panics.) -/
abbrev mvcc.kvHasher.WriteKeyValue.spec : Prop :=
  ∀ (hp : Loc) (h : kvHasher) (keep : GoMap) (dq : DFrac) (K : GMap Revision Unit)
    (key val : GoSlice) (k v : GoString) (dk dv : DFrac) (bs : List w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      hp ↦ h ∗ mvcc.kvHasherAt h bs ∗ ⌜mvcc.bucketKeyOk k ∧ h.keep' = keep⌝ ∗ ownMap keep dq K ∗
      key ↦*{dk} k ∗ val ↦*{dv} v }}
    (App (App (Val (hp @!! go.GoType.PointerType kvHasher.ty @!! go!"WriteKeyValue")) (Val #key))
      (Val #val))
  {{ RET #(); hp ↦ h ∗ mvcc.kvHasherAt h (bs ++ mvcc.kvHashOut h K k v) ∗ ownMap keep dq K ∗ key ↦*{dk} k ∗ val ↦*{dv} v }}

end spec

end EtcdGrove
end Perennial
