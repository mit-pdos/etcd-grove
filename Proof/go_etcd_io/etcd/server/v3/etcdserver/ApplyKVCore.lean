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
    (ua : GoInterface) (B : IProp GF := srvBeOwn s E lw)
    (Ch : apply.KChan GF := srvApi.srvChan γA lw) : IProp GF :=
  iprop(srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E Ch ∗ srvApplyKVW E Ch ua x ∗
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


/-- The backend identity fragment remains with apply while the observer holds the MVCC quarter. -/
theorem srvBeOwnLent_frag (s : Loc) (E : apply.AEnv GF) :
    srvBeOwnLent (GF := GF) s E lw ⊢ ∃ d : mvcc.KBReal, ⌜E.BkTie = srvBkTie d⌝ ∗
      dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) ∗
      (dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d) -∗ srvBeOwnLent s E lw) := by
  iintro H
  iunfold srvBeOwnLent at H
  icases H with ⟨%d, %Hd, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh, Hlink⟩
  iexists d
  isplitr
  · ipureintro; exact Hd
  iframe Hg
  iintro Hg
  iunfold srvBeOwnLent
  iexists d
  iframe Hbe Hg Hro Hpl Hrt Hlv Hsh Hlink
  ipureintro; exact Hd

/-- Taking a write token requires only the backend identity fragment. -/
theorem srvWTPool_take_extraLent [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (s : Loc) (E : apply.AEnv GF) (γp : WTNames) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvBeOwnLent s E lw ={⊤}=∗
      srvWT E ∗ srvBeOwnLent s E lw := by
  iintro #Hp Hr Hlc Hbo
  icases srvBeOwnLent_frag s E $$ Hbo with ⟨%d, %Hd, Hg, Hbo⟩
  imod srvWTPool_take_extra_d E γp d _ $$ Hp Hr Hlc Hg with ⟨Ht, Hg⟩
  ihave Hbo := Hbo $$ Hg
  ihave Ht : srvWT E $$ [Ht]
  · iunfold srvWT; iexists d; iunfold apply.bkWT; iframe Ht; ipureintro; exact Hd
  imodintro
  iframe Ht Hbo

/-- (2026-10-31, the snapshot track: #11's S6) **`s.KV().Commit()`'s resources, lent by the
shared row**: the store's backend share (`kvBk`'s half, B3: `KV.Commit.contract` takes any share), at
the environment's tie (lent with it), and a write-back token of it from the budget for the commit's write-back
(`srvWTPool_take_extraLent`, for a receipt and a later credit), the share given back after the commit.
(Strict M1, 2026-11-06: over mvcc's API, `KV.Commit.contract`'s `mvccBackend`; until then the store
writer's fragment and reader token, `txn.kvWriter`'s, and mvcc's `storeWT`.) -/
theorem srvApplyKVCore_commit [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (ua : GoInterface) (γp : WTNames) (Ch : apply.KChan GF := srvApi.srvChan γA lw) :
    ⊢ srvWTPool (GF := GF) E γp -∗ ⧗ 1 -∗ £ 1 -∗ srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch ={⊤}=∗
      ∃ B : mvcc.KBReal, mvcc.api.mvccBackend E.γ (1 : Qp).half B (E.Pk B) ∗ E.BkTie B ∗ srvWT E ∗
      (mvcc.api.mvccBackend E.γ (1 : Qp).half B (E.Pk B) -∗ E.BkTie B -∗ srvApplyKVCore s E γw γA lw x ua (srvBeOwnLent s E lw) Ch) := by
  iintro #Hp Hr Hlc Hc
  iunfold srvApplyKVCore at Hc
  icases Hc with ⟨Hua, #Hap, Hkv, Hbo, Hra, Hw⟩
  imod srvWTPool_take_extraLent s E γp $$ Hp Hr Hlc Hbo with ⟨Hwt, Hbo⟩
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
  ihave Hkv : srvApplyKVW E Ch ua x $$ [Huo Hsw Hmb Htk Htie Hll Hrd Hcmp]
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
