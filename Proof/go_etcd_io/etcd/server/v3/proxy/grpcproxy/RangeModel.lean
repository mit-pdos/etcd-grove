/- RangeRequestToOp preserves the decoded wire request modulo client sort normalization. -/
module
public import Spec.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeRequestToOp
public import Spec.go_etcd_io.etcd.client.v3.WithMinCreateRev

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy

/-- Options in the order in which the proxy builds its slice. -/
def rangeStart (e : GoString) : List (OpFull → OpFull) :=
  if e = [] then [] else [withRangeM e]

def rangeFilters (e : GoString) (rev limit : w64) (order target : w32)
    (minM maxM minC maxC : w64) : List (OpFull → OpFull) :=
  rangeStart e ++ [withRevM rev] ++ [withLimitM limit] ++
    [withSortM (W64 (sint.Z target)) (W64 (sint.Z order))] ++
    [withMaxCreateRevM maxC] ++ [withMinCreateRevM minC] ++
    [withMaxModRevM maxM] ++ [withMinModRevM minM]

def rangeOptions (e : GoString) (rev limit : w64) (order target : w32)
    (ser ko co : Bool) (minM maxM minC maxC : w64) : List (OpFull → OpFull) :=
  rangeFilters e rev limit order target minM maxM minC maxC ++
    (if co then [withCountOnlyM] else []) ++ (if ko then [withKeysOnlyM] else []) ++
    (if ser then [withSerializableM] else [])

theorem rangeModel (k e : GoString) (rev limit : w64) (order target : w32)
    (ser ko co : Bool) (minM maxM minC maxC : w64) :
    let gs := rangeOptions e rev limit order target ser ko co minM maxM minC maxC
    ¬ opGetPanics gs ∧ opGetModel k gs =
      proxyRange (txn.rangeOpOf k e rev limit order target ser ko co minM maxM minC maxC) := by
  cases e <;> cases ser <;> cases ko <;> cases co <;>
    simp [rangeOptions, rangeFilters, rangeStart, opGetPanics, proxyRange,
      txn.rangeOpOf, withMinCreateRevM, op_simps]

/-- For a request already in the form sent by the client (in particular the default
unsorted read), applying the proxy and serializing again preserves every field. -/
theorem rangeWireOf_proxyRange (k e : GoString) (rev limit : w64) (order target : w32)
    (ser ko co : Bool) (minM maxM minC maxC : w64)
    (h : ¬ (target = W32 0 ∧ order = W32 1)) :
    let o := txn.rangeOpOf k e rev limit order target ser ko co minM maxM minC maxC
    rangeWireOf (proxyRange o) = o := by
  have hn : ¬ (W64 (sint.Z target) = W64 0 ∧ W64 (sint.Z order) = W64 1) := by word
  have trunc (x : w32) : W32 (sint.Z (W64 (sint.Z x))) = x := by word
  simp only [↓reduceIte, rangeWireOf, proxyRange, withSortM, sortOrderWire, sortTargetWire, txn.rangeOpOf,
    hn, trunc]

end Perennial.EtcdGrove.grpcproxy
end
