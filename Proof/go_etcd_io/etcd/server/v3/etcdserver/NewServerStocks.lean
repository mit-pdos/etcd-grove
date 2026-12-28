/- Lean-first (no Rocq counterpart).

**`NewServer`'s stocks, named once** (d4-hSC, 2026-12-10): the counted stocks `NewServer`'s proofs
(`NewServer.lean`, `NewServerLent.lean`) restated each, here once (`etc/bounds-check.py`'s `stock`):
* `mvccReaders_rep`: `n` of the store's reader tokens are `n` single ones (R8, `mvccReaders_split.law`);
* `srvReqRdStock_new`, `srvServeStocks_new`: the requests' readers, which `start` lends, and the serving stock's list
  (#102 item 6, 2026-12-27);
* `srvServeSlots γn τ`: the `httpProcSlots` copies of `srvServeRes γn τ` that `http.Serve`'s handler
  borrows, one per request it serves (`InvRaftHandler.lean`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftHandler
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvServe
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

/-- `n` of the store's `Rev` slots are `n` single ones (`mvccRevSlots_split.law`). -/
theorem mvccRevSlots_rep (hRv : mvcc.api.mvccRevSlots_split.law (GF := GF)) (γ : mvcc.api.MvccName) :
    ∀ n, mvcc.api.mvccRevSlots (GF := GF) γ n ⊢ [∗list] _x ∈ List.replicate n (), mvcc.api.mvccRevSlots γ 1
  | 0 => by
    rw [List.replicate_zero]
    iintro -
    iapply BigSepL.bigSepL_nil.2
    itrivial
  | n + 1 => by
    iintro H
    icases (hRv γ n 1).1 $$ H with ⟨H, H1⟩
    ihave Hs := mvccRevSlots_rep hRv γ n $$ H
    rw [List.replicate_succ]
    iapply BigSepL.bigSepL_cons.2
    iframe H1 Hs

/-- **The requests' readers at `NewServer`** (#102 item 6, 2026-12-27): the request goroutines' store readers, the one
that was the compactor's, and the live flag's serving half, for `start` to lend (`srvStop.keep`). -/
theorem srvReqRdStock_new (hRS : mvcc.api.mvccReaders_split.law (GF := GF)) (γ : mvcc.api.MvccName) (γlv : GName) :
    ⊢ mvcc.api.mvccReaders (GF := GF) γ srvRevokePoolN -∗ mvcc.api.mvccReaders γ 1 -∗
      dghostVar γlv (DFrac.own (1 : Qp).half) false -∗ srvReqRdStock γ γlv := by
  iintro Hrd Hrd1 Hlv
  iunfold srvReqRdStock
  rw [show srvReqRdN = srvRevokePoolN + 1 from rfl]
  isplitl [Hrd Hrd1]
  · iapply (hRS γ srvRevokePoolN 1).2
    isplitl [Hrd]
    · iexact Hrd
    · iexact Hrd1
  · iexact Hlv

/-- **The serving stock's list at `NewServer`** (`srvServeStock`): from all of the store's `Rev` slots and `bemu`'s reader
slots for the two request pools, the compactor's `Rev` slot, and one with two of `bemu` for each request goroutine. -/
theorem srvServeStocks_new (hRv : mvcc.api.mvccRevSlots_split.law (GF := GF)) (s : Loc) (γ : mvcc.api.MvccName)
    (γbe γlv : GName) :
    ⊢ mvcc.api.mvccRevSlots (GF := GF) γ mvcc.api.mvccRevN -∗
      ([∗list] _x ∈ List.replicate srvRevokePoolN (), sync.ownRWMutex (srvBemuAddr s) (bemuP s γbe γlv)) -∗
      ([∗list] _x ∈ List.replicate srvRevokePoolN (), sync.ownRWMutex (srvBemuAddr s) (bemuP s γbe γlv)) -∗
      mvcc.api.mvccRevSlots γ 1 ∗
        [∗list] _x ∈ List.replicate srvRevokePoolN (),
          iprop((mvcc.api.mvccRevSlots γ 1 ∗ srvBemuReader s) ∗ srvBemuReaderAt s γbe γlv) := by
  iintro Hrv Hb1 Hb2
  have hN : mvcc.api.mvccRevN = srvRevokePoolN + 1 := by
    unfold mvcc.api.mvccRevN srvRevokePoolN backend.rdPoolN; omega
  rw [hN]
  icases (hRv γ srvRevokePoolN 1).1 $$ Hrv with ⟨Hrv, Hrv1⟩
  ihave Hrv := mvccRevSlots_rep hRv γ srvRevokePoolN $$ Hrv
  ihave Hb1 := replicate_mono _ (srvBemuReader (GF := GF) s) srvRevokePoolN
    (by iintro H; iunfold srvBemuReader; iexists γbe, γlv; iunfold srvBemuReaderAt; iexact H) $$ Hb1
  ihave Hb2 := replicate_mono _ (srvBemuReaderAt (GF := GF) s γbe γlv) srvRevokePoolN
    (by iintro H; iunfold srvBemuReaderAt; iexact H) $$ Hb2
  ihave Hsl := replicate_pair _ _ srvRevokePoolN $$ [Hrv Hb1]
  · isplitl [Hrv]
    · iexact Hrv
    · iexact Hb1
  ihave Hsl := replicate_pair _ _ srvRevokePoolN $$ [Hsl Hb2]
  · isplitl [Hsl]
    · iexact Hsl
    · iexact Hb2
  isplitl [Hrv1]
  · iexact Hrv1
  iexact Hsl

end defs

end EtcdGrove
end Perennial
