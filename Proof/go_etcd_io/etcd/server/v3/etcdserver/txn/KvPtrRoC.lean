/-
**A fresh key-value, frozen** (#81 route R-W, D1; F1's fix): mvcc's `kvPtrIs true` (a fresh
`*mvccpb.KeyValue`, owned, its unknown fields nil) as protobuf's frozen `KeyValue` (`EtcdPb.kvRoC`): its
fields made read-only, its hidden cells put in protobuf's invariant (`pbMsg_alloc`). What a reply holding
it (a `PrevKv`, a range's `Kvs`) needs for `dispatch`'s deferred `proto.Size`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbKeyValue

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The protobuf content of the model's key-value `kv` (no unknown fields). -/
def mvcc.kvCOf (kv : EtcdKv) : KvC :=
  ⟨kv.key, kv.createRev, kv.modRev, kv.version, kv.value, kv.lease, []⟩

/-- **A fresh key-value, frozen** (`kvRoC` at its content, unknown fields nil). -/
theorem mvcc.kvPtrIs_roC (p : Loc) (kv : EtcdKv) (E : CoPset) :
    mvcc.kvPtrIs (GF := GF) true p kv ⊢ |={E}=> kvRoC p (mvcc.kvCOf kv) := by
  unfold mvcc.kvPtrIs
  simp only [↓reduceIte]
  iintro ⟨%ks, %st, %sc, #Hk, %vs, #Hv, Hp⟩
  icases typedPointsto_not_null_dup _ _ _ $$ Hp with ⟨Hp, %Hnn⟩
  iStructNamed Hp
  ipersist Key
  ipersist CreateRevision
  ipersist ModRevision
  ipersist Version
  ipersist Value
  ipersist Lease
  ihave Hu : (slice.nil ↦* ([] : List w8)) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc mvccpb.KeyValue p st sc slice.nil [] E (ufWire_nil _)
    $$ [state sizeCache unknownFields Hu] with #Hpb
  · iframe
  imodintro
  iunfold kvRoC
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iunfold kvCells
    iexists ks, vs
    iunfold kvFields
    simp only [mvcc.kvCOf]
    iframe Key CreateRevision ModRevision Version Value Lease Hk Hv
  simp only [mvcc.kvCOf]
  iframe Hpb
  ipureintro; exact ufWire_nil _

end lemmas

end EtcdGrove
end Perennial
