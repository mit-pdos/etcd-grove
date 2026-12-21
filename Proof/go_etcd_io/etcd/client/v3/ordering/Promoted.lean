/-
Lean-first (no Rocq counterpart).

# The ordering KV's promoted methods (#101 item 8, 2026-12-21)

`*kvOrdering` embeds `clientv3.KV` and declares no `Put`, `Delete` or `Do`: Go promotes the embedded interface
value's, so `kv.Put(...)` is `kv.KV.Put(...)` (the translation's `ptr_Put_unfold`, ..., which `ordering.toml` asks
for). With the `KV` field holding the view `v`, the wrapper's `Put`, `Delete` and `Do` are therefore `v`'s
(`kvViewPut`, `kvViewDelete`, `kvViewDo`), unchecked.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ordering.Obj

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace ordering

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 client

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.client.v3.ordering.Assumptions]

theorem kvOrdering_Put (kv : Loc) (v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) :
    typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"KV" kv) (GoInterface.ok v)
      DFrac.discard ∗ kvViewPut v p γ wl dup ⊢
    kvViewPut (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty, #kv⟩ p γ wl dup := by
  iintro ⟨#HKV, #HP⟩
  iunfold kvViewPut
  iintro !> %ctx %cd %key %val %sl %opts %Q %Φ !> Hpre HΦ
  dsimp only
  wp_method_call
  wp_call
  try wp_auto
  iunfold kvViewPut at HP
  wp_apply HP $$ %ctx %cd %key %val %sl %opts %Q [$Hpre] as %resp %err Hpost
  iapply HΦ $$ Hpost

theorem kvOrdering_Delete (kv : Loc) (v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) :
    typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"KV" kv) (GoInterface.ok v)
      DFrac.discard ∗ kvViewDelete v p γ wl dup ⊢
    kvViewDelete (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty, #kv⟩ p γ wl
      dup := by
  iintro ⟨#HKV, #HP⟩
  iunfold kvViewDelete
  iintro !> %ctx %cd %key %sl %opts %Q %Φ !> Hpre HΦ
  dsimp only
  wp_method_call
  wp_call
  try wp_auto
  iunfold kvViewDelete at HP
  wp_apply HP $$ %ctx %cd %key %sl %opts %Q [$Hpre] as %resp %err Hpost
  iapply HΦ $$ Hpost

theorem kvOrdering_Do (kv : Loc) (v : GoInterfaceOk) (p : GoString) (γ : KVNames) (wl : Option KVWl)
    (dup : Bool) :
    typedPointsto (structFieldRef go_etcd_io.etcd.client.v3.ordering.kvOrdering go!"KV" kv) (GoInterface.ok v)
      DFrac.discard ∗ kvViewDo v p γ wl dup ⊢
    kvViewDo (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.client.v3.ordering.kvOrdering.ty, #kv⟩ p γ wl dup := by
  iintro ⟨#HKV, #HP⟩
  iunfold kvViewDo
  iintro !> %ctx %cd %op %o %W %Q %Φ !> Hpre HΦ
  dsimp only
  wp_method_call
  wp_call
  try wp_auto
  iunfold kvViewDo at HP
  wp_apply HP $$ %ctx %cd %op %o %W %Q [$Hpre] as %r %err Hpost
  iapply HΦ $$ Hpost

end proof

end ordering
end EtcdGrove
end Perennial
