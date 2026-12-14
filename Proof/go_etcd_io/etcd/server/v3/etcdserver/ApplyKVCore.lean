/-
**The apply thread's applier row without its auth part** (the auth plan's E3p, 2026-10-27;
`notes/decisions.md`, "E3p of the auth plan"): `srvApplyKVCore`, what the mode-off row
`srvApplyKV` and the mode-`on` row `srvApplyKVOn` share (the uber-applier at the field, its
applier facts, the KV writer, the backend's ownership, the minted revisions and the wait), the
footprint of `EtcdServer.snapshot`'s contract, which touches no auth store. `srvApplyKV_core`: the
mode-off row lends it (the mode-`on` row's, `srvApplyKVOn_core`, is in `ApplyNormalOn.lean`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section core
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The applier row's part shared by both auth modes** at the uber-applier `ua` (`srvApplyKV`'s
without the auth store's apply-side resource). The snapshot window
can carry a timer observer in the backend resource `B`. -/
def srvApplyKVCore (s : Loc) (E : apply.AEnv GF) (γw : GName) (γA : ApplyNames) (lw : GName) (x : apply.ApplyKV)
    (ua : GoInterface) (B : IProp GF := srvBeOwn s E lw) : IProp GF :=
  iprop(srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗ srvApplyKVW E (srvApi.srvChan γA lw) ua x ∗
    B ∗
    revAuth E x.log ∗
    ∃ (w : GoInterface) (RD : IProp GF), srvWAddr s ↦□ w ∗
      waitOk w RD (fun ot id => waitRegdOpt γw id ot) (fun ot id => waitGoneOpt γw id ot) ∗ RD)

/-- The mode-off row lends its shared part. -/
theorem srvApplyKV_core (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV) :
    srvApplyKV (GF := GF) s E γw γA lw x ⊢
      ∃ ua, srvApplyKVCore s E γw γA lw x ua ∗ (srvApplyKVCore s E γw γA lw x ua -∗ srvApplyKV s E γw γA lw x) := by
  iintro H
  iunfold srvApplyKV at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hra, Har, Hw, Hrd⟩
  iexists ua
  isplitl [Hua Hkv Hbo Hra Hw]
  · iunfold srvApplyKVCore
    isplitl [Hua]
    · iexact Hua
    isplitr
    · iexact Hap
    isplitl [Hkv]
    · iexact Hkv
    isplitl [Hbo]
    · iexact Hbo
    isplitl [Hra]
    · iexact Hra
    iexact Hw
  iintro Hc
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, -, Hkv, Hbo, Hra, Hw⟩
  iunfold srvApplyKV
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  isplitl [Hra]
  · iexact Hra
  isplitl [Har]
  · iexact Har
  isplitl [Hw]
  · iexact Hw
  iexact Hrd


/-- (2026-10-31, the snapshot track: #11's S6) **`s.KV().Commit()`'s resources, lent by the
shared row**: the store's backend share (`kvBk`'s half, B3: `KV.Commit.contract` takes any share), at
the environment's tie (lent with it), and a write-back token of it from the budget for the commit's write-back
(`srvWTPool_take_extra`, for a receipt and a later credit), the share given back after the commit.
(Strict M1, 2026-11-06: over mvcc's API, `KV.Commit.contract`'s `mvccBackend`; until then the store
writer's fragment and reader token, `txn.kvWriter`'s, and mvcc's `storeWT`.) -/
theorem srvApplyKVCore_commit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (ua : GoInterface) (γp : WTNames) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvApplyKVCore s E γw γA lw x ua ={⊤}=∗
      ∃ B : mvcc.KBReal, mvcc.api.mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ E.BkTie B ∗ srvWT E ∗
      (mvcc.api.mvccBackend E.γ (1 : Qp).half B (E.Pk B) -∗ E.BkTie B -∗ srvApplyKVCore s E γw γA lw x ua) := by
  iintro #Hp Hr Hlc Hc
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, #Hap, Hkv, Hbo, Hra, Hw⟩
  imod srvWTPool_take_extra s E γp $$ Hp Hr Hlc Hbo with ⟨Hwt, Hbo⟩
  iunfold srvApplyKVW at Hkv
  icases Hkv with ⟨%wn, %Hwn, Hkv⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hpe, Huo, Hko, Hcmp⟩
  iunfold apply.kvOwn at Hko
  icases Hko with ⟨Hsw, Hbk, Hll, Hrd⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, #Hhk, Htie⟩
  imodintro
  iexists B
  iframe Hmb Hwt Htie
  iintro Hmb Htie
  ihave Hkv : srvApplyKVW E (srvApi.srvChan γA lw) ua x $$ [Huo Hsw Hmb Htk Htie Hll Hrd Hcmp]
  · iunfold srvApplyKVW
    iexists wn
    isplitr
    · ipureintro; exact Hwn
    iunfold apply.applyKV
    iexists p
    isplitr
    · ipureintro; exact Hpe
    iframe Huo Hcmp
    iunfold apply.kvOwn
    iframe Hsw Hll Hrd
    iunfold apply.kvBk
    iexists B
    iframe Hmb Htk Hhk Htie
  iunfold srvApplyKVCore
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  isplitl [Hra]
  · iexact Hra
  iexact Hw

end core

end EtcdGrove
end Perennial
