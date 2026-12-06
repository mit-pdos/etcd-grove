/-
Lean-first (no Rocq counterpart).

# linkvtxn: the server's start state is the model's initial one (linkv-txn stage G)

As linkv's `Boot.lean` did: a new member's KV state is the KV model of its bootstrap log, conf changes
only, which change no KV state (`linkv.kvRaftOf_boot`, `BootKV.lean`), so it is the start log `[[], []]`'s: no
key, at revision `1`. That state is good (`GoodKV`) and its model state is the model's initial
one (`mInit`), what `linkvInv_alloc` takes (`linkvInv_alloc_boot`). (`linkv.kvRaftOf_boot` was
`linkv/Boot.lean`'s until linkv was retired, 2026-10-22, `notes/decisions.md` D34.)
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Inv
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.BootKV

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

namespace etcd_txnlin

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- **`linkvInv_alloc` at a new member's start state** (see the file header). -/
theorem linkvInv_alloc_boot (γk : KVNames) (hlog : γk.log0 = [[], []])
    (ccOk : w32 → List w8 → Prop) (ps : List w64) (bootLog : List EntryM)
    (hb : srvBootLogOk ps bootLog) (Em : CoPset) :
    etcdKV (GF := GF) γk (kvModelSt γk (bootEntries bootLog)) ⊢
      |={Em}=> ∃ γ : LinkvNames, linkvInv γ γk ∗ linkvState γ (linkv.pInit TS) := by
  have h : kvModel γk (bootEntries bootLog) = [[], []] := by
    rw [kvModel_bootE _ ps bootLog hb, hlog]
  unfold kvModelSt
  exact linkvInv_alloc γk _ (goodKV_empty _ (by rw [h, kvStateOf_kvs]; rfl))
    (linkv.absSt_init _ (by rw [h, kvStateOf_kvs]; rfl) (by rw [h, kvStateOf_rev]; rfl)) Em

end alloc

end etcd_txnlin
end EtcdGrove
end Perennial
