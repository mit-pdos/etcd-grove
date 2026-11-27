module
public import Proof.k8s_io.utils.third_party.forked.golang.btree.Defs
public import Proof.k8s_io.utils.third_party.forked.golang.btree.Model
public import Proof.k8s_io.utils.third_party.forked.golang.btree.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace btree

open Iris Iris.BI k8s_io.utils.third_party.forked.golang.btree

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.utils.third_party.forked.golang.btree.Assumptions]

/-- `(*BTree[T]).Get(key)`: the item with `key`'s key, if any (at any fraction). `key` is a
probe (`ItemOrder.probe`: an item, by default), kept. -/
abbrev BTree.Get.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] {K : Type} (o : ItemOrder GF V K) (t : Loc) (dq : DFrac) (s : List (V × K)) (key : V) (k : K) (pq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.utils.third_party.forked.golang.btree ∗ ownBTree o t dq s ∗ o.probe key k pq }}
    (App (Val (t @!! go.GoType.PointerType (BTree.ty T) @!! go!"Get")) (Val #key))
  {{ RET (PairV #((lookup s k).getD (zero_val V)) #((lookup s k).isSome)); ownBTree o t dq s ∗ o.probe key k pq }}

end spec

end btree
end EtcdGrove
end Perennial
