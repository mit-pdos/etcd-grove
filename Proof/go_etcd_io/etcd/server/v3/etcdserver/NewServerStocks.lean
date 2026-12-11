/- Lean-first (no Rocq counterpart).

**`NewServer`'s stocks, named once** (d4-hSC, 2026-12-10): the counted stocks `NewServer`'s proofs
(`NewServer.lean`, `NewServerLent.lean`) restated each, here once (`etc/bounds-check.py`'s `stock`):
* `mvccReaders_rep`: `n` of the store's reader tokens are `n` single ones (R8, `mvccReaders_split.law`);
* `srvServeSlots γn τ`: the `httpProcSlots` copies of `srvServeRes γn τ` that `http.Serve`'s handler
  borrows, one per request it serves (`InvRaftHandler.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.net.http.Boundary
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The `httpProcSlots` copies of `srvServeRes γn τ` (`http.Serve`'s handler borrows one per
request). -/
def srvServeSlots (γn : NetNames GF) (τ : SrvTr GF) : IProp GF :=
  iprop([∗list] _x ∈ List.replicate http.httpProcSlots (), srvServeRes γn τ)

/-- (R8) `n` of the store's reader tokens are `n` single ones (`mvccReaders_split.law`). -/
theorem mvccReaders_rep (hRS : mvcc.api.mvccReaders_split.law (GF := GF))
    (γ : mvcc.api.MvccName) :
    ∀ n, mvcc.api.mvccReaders (GF := GF) γ n ⊢
      [∗list] _x ∈ List.replicate n (), mvcc.api.mvccReaders γ 1
  | 0 => by
    rw [List.replicate_zero]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | n + 1 => by
    iintro H
    icases (hRS γ n 1).1 $$ H with ⟨H, H1⟩
    ihave Hs := mvccReaders_rep hRS γ n $$ H
    rw [List.replicate_succ]
    iapply BigSepL.bigSepL_cons.2
    iframe H1 Hs

end defs

end EtcdGrove
end Perennial
