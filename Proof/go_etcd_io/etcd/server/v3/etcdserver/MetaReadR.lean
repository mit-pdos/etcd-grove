/- Lean-first (no Rocq counterpart).

**The read of the raft-term key** (walcu C12, 2026-12-11; the slice of robust-4b's `InvCindex.lean` M5 bootfix change,
coordinator-E #84 7590592943 / 7592192215 / 7592216389, ported as new definitions so that no existing spec moves):
`metaValsR`, `metaRangeSpecR`, and `metaReadTxR`, which is `metaReadTx` (InvCindex.lean) with the raft-term key's
read under the same token. For `schema.ReadConsistentIndexRaftTerm` (`catchUpWithBackend`, `bootstrap.go:768`,
developer invariant I-CU: the catch-up reads the term the backend saved with its consistent index).

Defs tier. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCindex

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.storage

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (M5 bootfix, 2026-12-10, coordinator-E #84 7590592943) `vs` is what `UnsafeRange` returns for the raft-term
key (`consistentIndexRaftTerm`, `schema/cindex.go:64-70`) when `schema.UnsafeReadConsistentIndexRaftTerm` reads `r`
of it (`metaRaftTermOf`, `CindexBackend.lean`): for `some (i, t)` one value, the 16 bytes `u64Be i ++ u64Be t`;
for `none` no value, or one whose length is not 16; each readable while `Tok` is held (a fraction of it, given
back with `Tok`). -/
def metaValsR (Tok : IProp GF) (vs : GoSlice) (r : Option (w64 × w64)) : IProp GF :=
  match r with
  | some (i, t) => iprop(∃ s : GoSlice, vs ↦*□ [s] ∗
      □ (Tok -∗ ∃ dq : DFrac, s ↦*{dq} (u64Be i ++ u64Be t) ∗ (s ↦*{dq} (u64Be i ++ u64Be t) -∗ Tok)))
  | none => iprop(vs ↦*□ ([] : List GoSlice) ∨ ∃ s : GoSlice, vs ↦*□ [s] ∗
      □ (Tok -∗ ∃ (dq : DFrac) (bs : List w8), ⌜bs.length ≠ 16⌝ ∗ s ↦*{dq} bs ∗ (s ↦*{dq} bs -∗ Tok)))

instance metaValsR_persistent (Tok : IProp GF) (vs : GoSlice) (r : Option (w64 × w64)) :
    Persistent (metaValsR Tok vs r) := by
  unfold metaValsR; split <;> infer_instance

/-- (M5 bootfix, 2026-12-10, coordinator-E #84 7590592943; corrected #84 7592192215/7592216389) **The read of the
raft-term key**: `UnsafeRange` of the reader `r` on the `Meta` bucket's `consistentIndexRaftTerm` key (no end key, no
limit), holding the token `Tok` (lent, given back with the result), returns `metaValsR Tok vs x` of some value `x`
it read, of which `ViewR x` holds: the callee chooses `x`, and `ViewR` is a fact the producer guarantees of what it
really read (default: none). (Until 7592216389 a caller-supplied read AU `|={⊤,E}=> ∃ x, ViewR x ∗ …`: with a view
that does not pin one value under ghost authority, as `fun _ => True`, the caller chose `x`, and could "prove" the read
returns any value: false of Go.) -/
def metaRangeSpecR (r : GoInterfaceOk) (ViewR : Option (w64 × w64) → IProp GF)
    (Tok : IProp GF) : IProp GF :=
  iprop(∀ (b : GoInterface) (key : GoSlice) (Φ : val → IProp GF),
    globalAddr schema.Meta ↦□ b -∗ key ↦*□ schema.raftTermKeyBytes -∗ Tok -∗
    (∀ (x : Option (w64 × w64)) (ks vs : GoSlice), ViewR x -∗ metaValsR Tok vs x ∗ Tok -∗ Φ (PairV #ks #vs)) -∗
    WP (App (App (App (App (Val #(methods r.ty go!"UnsafeRange" r.v)) (Val #b)) (Val #key))
          (Val #(slice.nil))) (Val #(W64 0))) {{ Φ }})

/-- (I-CU) `metaReadTx` with, under the same token, the read of the raft-term key, of which `ViewR` holds
(`metaRangeSpecR`, the callee's choice of value), for `schema.ReadConsistentIndexRaftTerm`. -/
def metaReadTxR (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF) (RT : IProp GF)
    (ViewR : Option (w64 × w64) → IProp GF) : IProp GF :=
  iprop(□ ({{ RT }} (App (Val #(methods rt.ty go!"RLock" rt.v)) (Val #()))
    {{ RET #(); ∃ Tok : IProp GF, Tok ∗ metaReader rt E View (fun _ => iprop(True)) Tok ∗
        □ svRangeSpec rt Tok ∗ □ metaRangeSpecR rt ViewR Tok ∗
        □ ({{ Tok }} (App (Val #(methods rt.ty go!"RUnlock" rt.v)) (Val #())) {{ RET #(); RT }}) }}))

instance metaReadTxR_persistent (rt : GoInterfaceOk) (E : CoPset) (View : MetaCI → IProp GF)
    (RT : IProp GF) (ViewR : Option (w64 × w64) → IProp GF) : Persistent (metaReadTxR rt E View RT ViewR) := by
  unfold metaReadTxR; infer_instance

end defs

end EtcdGrove
end Perennial
