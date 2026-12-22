/-
Lean-first (no Rocq counterpart).

# txnwork: what the calls take (kvscw, #84, 2026-12-06)

`kvCli cl api γ`: the `*Client` `cl` whose `KV` field is the `*kv` `api` of etcd's KV `γ` (`isKv`), a client
that sends each write once (`dup = false`: what the refusal outcomes of `kv.Put.spec`/`txn.Commit.spec`
need). What `callRange`, `callPut`, `callDel`, `callTxn`, `call` take of the client; `cl.Put` (and the
others) is `(*kv).Put` through that field (`ptr_Put_unfold`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Refine
public import Proof.go_etcd_io.etcd.client.v3.KVService
public import Proof.go_etcd_io.etcd.client.v3.InvClientNew

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI client

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **A KV client of `γ`** (see the file header). -/
def kvCli (cl api : Loc) (γ : KVNames) : IProp GF :=
  iprop(clientF cl go!"KV" ↦□ interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty) #api ∗
    isKv api γ false)

instance kvCli_persistent (cl api : Loc) (γ : KVNames) : Persistent (kvCli (GF := GF) cl api γ) := by
  unfold kvCli; infer_instance

/-- One read-only key-value, as a list. -/
theorem kvsIs_one (p : Loc) (v : EtcdKv) : txn.kvIs (GF := GF) p v ⊢ txn.kvsIs [p] [v] := by
  unfold txn.kvsIs
  iintro #H
  isplitl []
  · ipureintro; rfl
  imodintro
  iintro %i %q %w %hq %hw
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq hw
    subst hq; subst hw; iexact H
  | succ i => simp at hq

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
