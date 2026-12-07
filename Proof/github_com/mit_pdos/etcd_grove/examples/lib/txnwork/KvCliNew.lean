/-
Lean-first (no Rocq counterpart).

# `New`'s client is a `kvCli` (kvscw-tw20, #84, 2026-12-06)

What the workload's users (`txnlin`'s `Main`, `partition`'s `Main`) give `Apply`: `New`'s client of
members `ms` at the KV `γk` (each member's KV names the same as `γk`'s, `kvSame`), sending a write at
most once, with etcd's KV calls registered at each member, the store's receipts bounded, is a
`kvCli` of `γk` (as `client.isKv_of_newClient`, without its update: its `KV` field is a `*kv` client
of `γk`, `isKv_of_members`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.CallDefs
public import Proof.go_etcd_io.etcd.client.v3.KvOfNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **`New`'s client is a `kvCli`** (see the file header). -/
theorem kvCli_of_newClient (cl : Loc) (ms : List (SrvAt GF)) (eps : List GoString) (V : WEnv GF)
    (γk : KVNames) (heps : ms.map SrvAt.addr = eps) (hst : ∀ x ∈ ms, kvSame x.γr.kv γk)
    (hrb : receiptBound GF ≤ 2 ^ 62) :
    isNewClient cl eps V ∗ clientWriteOnce cl eps ∗ ([∗list] x ∈ ms, kvRegsAt x) ⊢
      ∃ api : Loc, kvCli cl api γk := by
  subst heps
  iintro ⟨#Hnc, #Hwo, #Hreg⟩
  iunfold clientWriteOnce at Hwo
  icases Hwo with %Hwo
  iunfold isNewClient at Hnc
  icases Hnc with ⟨-, -, ⟨%api, #Hkvf, #Hkv⟩, -⟩
  iexists api
  unfold kvCli
  isplitr
  · iExactEq Hkvf; rfl
  iapply (isKv_of_members api γk false ms hst
    (fun _ x hx => Hwo x.addr (List.mem_map_of_mem hx)) hrb)
  iframe #
  unfold kvRegs
  iexact Hreg

end proofs

end etcd_txnlin
end EtcdGrove
end Perennial
