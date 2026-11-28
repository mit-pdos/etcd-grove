/-
`kvHasher.shouldWriteKeyValue` (`hash.go`): the filter of `kvHasher.WriteKeyValue`, factored out by
etcd-io/etcd#21202 (pr-nocrash, 2026-11-27).
-/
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

/-- `h.shouldWriteKeyValue(k)` on a hasher whose `keep` map is the one read (at a fraction, given
back), of a key of the `key` bucket (`bucketKeyOk`: `BytesToBucketKey` panics on any other): it
returns whether `WriteKeyValue` hashes the pair; the hasher and the key are only read. (Only the
absence of a panic is stated: no caller's spec says which pairs are hashed.) -/
abbrev mvcc.kvHasher.shouldWriteKeyValue.spec : Prop :=
  ∀ (hp : Loc) (h : kvHasher) (keep : GoMap) (dq : DFrac) (K : GMap Revision Unit)
    (key : GoSlice) (k : GoString) (dk : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc ∗
      hp ↦ h ∗ ⌜mvcc.bucketKeyOk k ∧ h.keep' = keep⌝ ∗ ownMap keep dq K ∗ key ↦*{dk} k }}
    (App (Val (hp @!! go.GoType.PointerType kvHasher.ty @!! go!"shouldWriteKeyValue"))
      (Val #key))
  {{ (b : Bool), RET #b; hp ↦ h ∗ ownMap keep dq K ∗ key ↦*{dk} k }}

end spec

end EtcdGrove
end Perennial
