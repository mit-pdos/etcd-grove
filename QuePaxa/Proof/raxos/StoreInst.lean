/-
The memory of `sync.Map` and of `ClientBatchStore` (the lab's `StoreInst.lean`), sorry-free.

Perennial's generated `TypedPointsto`/`IntoValTypedUnderlying` instances of `ClientBatchStore`
(`raxos/replica/src`, whose one field is a `sync.Map`) take `sync`'s package assumptions. Here, of high
priority: `sync.Map`'s are the main tree's (`Proof/sync/MapDefs.lean`, restated over Perennial's model of
`sync.Map`, an `atomic.Pointer` to an immutable list; until 2026-12-16 over the axioms `syncMapHtm_tp`,
`syncMapHtm_ivt`, on the axiomatized `internal/sync.HashTrieMap`); `ClientBatchStore`'s are the generated
definitions restated over them, so that every proof that allocates, splits or calls into a store uses these.
-/
module

public import QuePaxa.Proof.raxos.Hyp
public import Proof.sync.MapDefs
public import QuePaxa.GeneratedProof.raxos.replica.src

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI


namespace raxos.replica.src.ClientBatchStore

section def_
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

attribute [local instance] go.tagged_internal_inst

instance (priority := high) ClientBatchStore_typed_pointsto' :
    TypedPointsto (GF := GF) raxos.replica.src.ClientBatchStore where
  typedPointstoDef l v dq := iprop(
    "clientBatches" ∷ typedPointsto (structFieldRef raxos.replica.src.ClientBatchStore go!"clientBatches" l)
      v.clientBatches' dq ∗
    "_" ∷ True)
  typedPointstoDef_dfractional := by solve_typed_pointsto_dfractional
  typedPointstoDef_timeless := by solve_typed_pointsto_timeless
  typedPointsto_agree := by solve_typed_pointsto_agree

instance (priority := high) ClientBatchStore_into_val_typed' [raxos.replica.src.Assumptions] :
    IntoValTypedUnderlying (GF := GF) raxos.replica.src.ClientBatchStore
      raxos.replica.src.ClientBatchStore.underlying := by
  solve_into_val_typed_struct

instance (priority := high) ClientBatchStore_access_load_clientBatches' (l : Loc)
    (v : raxos.replica.src.ClientBatchStore) (dq : DFrac) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef raxos.replica.src.ClientBatchStore go!"clientBatches" l) v.clientBatches' dq)
      (typedPointsto (structFieldRef raxos.replica.src.ClientBatchStore go!"clientBatches" l) v.clientBatches' dq)
      (typedPointsto l v dq) (typedPointsto l v dq) := by
  solve_pointsto_access_struct

instance (priority := high) ClientBatchStore_access_store_clientBatches' (l : Loc)
    (v : raxos.replica.src.ClientBatchStore) (clientBatches' : sync.Map) :
    AccessStrict (PROP := IProp GF)
      (typedPointsto (structFieldRef raxos.replica.src.ClientBatchStore go!"clientBatches" l) v.clientBatches' (DFrac.own 1))
      (typedPointsto (structFieldRef raxos.replica.src.ClientBatchStore go!"clientBatches" l) clientBatches' (DFrac.own 1))
      (typedPointsto l v (DFrac.own 1))
      (typedPointsto l ({ v with clientBatches' := clientBatches' } : raxos.replica.src.ClientBatchStore) (DFrac.own 1)) := by
  solve_pointsto_access_struct

end def_

end raxos.replica.src.ClientBatchStore

end Perennial
