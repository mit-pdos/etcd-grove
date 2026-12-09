/-
Lean-first (no Rocq counterpart).

# The cached read's clock update (#90, P3)

`get`'s cached read (`e.owned && time.Now().Before(e.deadline)`, `notes/lease-timing-scw-proof.md`, Phase 5,
"Session 10") linearizes at the clock read: `time.Now.atomicSpec`'s caller update (`Clock.readAU`) runs with the real
time's authority. `cachedRead_readAU` is that update for an owned entry (R2's element `L ↪[γn.o] some (k, v)`, the
promise `validUntilK Γ.kv L X`, the anchor `a` with `deadlineOk a d X`): at a reading `mono` before the deadline
(`mono < d.ext + a.s`, what `Before` true says once `t.ext = mono − a.s`), S3's drift bound from the anchor
(`Clock.readingDrift`, the reading's `bootReading`) puts the read's real time below `X` (`deadlineOk_reach`), so
`ltNode_cachedRead` fires the Get's slot update at the cached value (under the clock tie, the extension's authority
is the KV names', `ownRealTime_K`). The element is kept either way.

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.CacheDefs
public import GooseLang.Ext.Clock.ReadingDrift

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode Net client Clock
open go_etcd_io.etcd.server.v3.etcdserver etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The cached read's clock update** (see the file header). -/
theorem cachedRead_readAU (γ : LtNames) (γn : LtNodeNames) (Γ : DistView) (i : Input) (hk0 : i.Kind' = W64 0)
    (hin : ltInOk i) (L : w64) (v : GoString) (X : Rat) (a : ClockAnchor) (d : time.Time)
    (htie : clockTie (hG := hG) Γ.kv) (hS3 : ClockStepSat ReadingCond) (hd : deadlineOk a d X)
    (Ψ : Output → IProp GF) :
    inv ltNodeN (ltNodeBody (GF := GF) γ γn Γ) ⊢ □ ltLin γ ltEop i Ψ -∗
      L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) -∗ validUntilK Γ.kv L X -∗ cacheAnchor a -∗
      Clock.readAU a.mono (fun _ mono => iprop(L ↪[γn.o] (some (i.Key', v) : Option (GoString × GoString)) ∗
        (⌜sint.Z mono < sint.Z d.ext' + sint.Z a.s⌝ -∗ Ψ (cachedOut v)))) := by
  iintro #Hinv #HL Hel #Hv #Hanc
  unfold Clock.readAU
  iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hmh Ho
  ihave #Hbr := Clock.bootReading_intro hist sec nsec mono τ' Hc $$ Hmh
  iunfold cacheAnchor at Hanc
  icases Hanc with ⟨-, #Hrta, -, #Hba⟩
  ihave %Hpair := Clock.readingDrift (a.mono, a.τ) (mono, τ') $$ [Hba Hbr]
  · iframe Hba Hbr
  ihave ⟨⟨Ho, -⟩, %hτ⟩ := persistent_entails_left (realTimeLb_valid τ' a.τ) $$ [Ho]
  · iframe Ho Hrta
  by_cases hc : sint.Z mono < sint.Z d.ext' + sint.Z a.s
  · have hdr : driftOk (a.mono, a.τ) (mono, τ') := driftOk_of_pair hτ (Hpair hS3)
    have hX := deadlineOk_reach hd hdr hc
    ihave Ht := (ownRealTime_K Γ.kv htie τ').1 $$ Ho
    imod ltNode_cachedRead γ γn Γ i hk0 hin L v X τ' hX Ψ $$ Hinv HL Hel Hv Ht with ⟨Ht, Hel, HΨ⟩
    ihave Ho := (ownRealTime_K Γ.kv htie τ').2 $$ Ht
    imodintro
    dsimp only
    iframe Ho Hel
    iintro -
    iexact HΨ
  · imodintro
    dsimp only
    iframe Ho Hel
    iintro %h
    exact absurd h hc

end defs

end leasetiming
end EtcdGrove
end Perennial
