/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__leaseFreshRead.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety): `time.Now()`, a `context.WithTimeout` child of the
server's context `s.ctx` (`srvLeadCheckOk`'s, a context), and a linearizable read on it (`isReadNotify`,
as `ensureLeadership`'s). Until `lease-fix4` (2026-12-07) the read ran at the caller's context, whose
weak case (a gRPC stream's) had no read contract: a `sorry`. (#90 S7b, pg38; coordinator-E #84 7601674157) The
clock read is `time.Now.atomicSpec`'s, keeping the reading's real time `τ'`; right after it returns, before the read,
in a revocable deployment, a registration at `τ'` (`leaseFreshRead_register`: the mirror raised to `τ'`,
`register_mint`), and the read at the index that covers the registration's committed prefixes
(`appliedPrefixLb_of_regs`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseFreshRead
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__ReqTimeout
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeadCheck
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTimeGhost
public import Spec.time.NowAtomic

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (#90 S7b, pg38) **`leaseFreshRead`'s registration**: at a reached real time `τ` (the clock read's), a committed
index `ci` to read at, and in a revocable deployment a registration at `τ` whose listed claims' committed prefixes a
read that succeeded at `ci` makes applied (the mirror raised to `τ`, `register_mint`, `appliedPrefixLb_of_regs`);
outside a revocable deployment the index `0`. -/
theorem leaseFreshRead_register [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (γr : ReadNames) (τ : Nat) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ realTimeLb (G := hG.goose_globalGS) τ -∗
      |={⊤}=> ∃ ci : w64, committedAtLeast γr ci ∗ (⌜γr.kv.lm = .revocable⌝ -∗
        ∃ (i : Nat) (S : List w64), monoListIdxOwn γr.kv.lt.rg i (((τ : Rat), S) : Rat × List w64) ∗
          (readIndexOk γr ci -∗ □ ∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel,
            monoListLbOwn γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝ ∗ appliedPrefixLb γr P)) := by
  iintro #Hkv #Hτ
  by_cases hrev : γr.kv.lm = .revocable
  · iunfold kvInv at Hkv
    icases Hkv with ⟨-, -, #Hlt, -⟩
    iunfold leaseTimeInvK at Hlt
    icases Hlt with ⟨-, #Hpromo, #Htie⟩
    ihave #Hx := Htie $$ %hrev
    imod (leasetiming.clockTieX_raiseH γr.kv ⊤ CoPset.subseteq_top τ) $$ Hx Hτ with #HτK
    imod (register_mint γr.kv γr.raft ⊤ CoPset.subseteq_top (τ : Rat)) $$ Hpromo HτK
      with ⟨%i, %S, #Hidx, #Hall⟩
    imod (appliedPrefixLb_of_regs γr S) $$ Hall with ⟨%ci, #Hc, Hrd⟩
    imodintro
    iexists ci
    iframe Hc
    iintro %_
    iexists i, S
    iframe Hidx Hrd
  · imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
    imodintro
    iexists (W64 0)
    isplitl
    · iapply committedAtLeast_of_lb γr (W64 0)
      rw [show uint.nat (W64 0) = 0 from rfl]
      iexact H0
    · iintro %hl
      exact absurd hl hrev

set_option maxHeartbeats 2000000 in
theorem EtcdServer.leaseFreshRead.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hReqT : config.ServerConfig.ReqTimeout.spec (GF := GF) (hG := hG))
    (hNow : time.Now.atomicSpec (GF := GF) (hG := hG)) :
    EtcdServer.leaseFreshRead.spec (GF := GF) (hG := hG) := by
  intro s E γr et tm au c0
  wp_start as ⟨#Hr, #Het, #Htm, Hrrd, #Hc0⟩
  ihave #Hr' := Hr
  iunfold isServerReadM at Hr'
  icases Hr' with ⟨%v, #Hw⟩
  iunfold srvReadFieldsAtM at Hw
  ihave #Hw' := Hw
  ihave #Hw'' := Hw
  icases Hw'' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hkvu, -⟩
  iunfold srvKVInvsU at Hkvu
  icases Hkvu with ⟨#Hkvs, -⟩
  iunfold srvKVInvs at Hkvs
  icases Hkvs with ⟨#Hkv, -⟩
  icases Hw with ⟨#Hread, #HisRead, -⟩
  icases Hw' with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, #Hlck, -⟩
  iunfold srvLeadCheckOk at Hlck
  icases Hlck with ⟨-, -, ⟨%ctx, %cd, #Hctxf, #Hctx, -⟩⟩
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  imod machineClockLb_min with #Hmclk
  -- the clock read, its real time `τ'` kept (`readAU_reading`)
  wp_apply (hNow _ (fun τ' mono => iprop(True ∗ Clock.bootReading (GF := GF) (hG := hG) (mono, τ') ∗
      realTimeLb (G := hG.goose_globalGS) τ'))) $$ [$Ptime $Hmclk]
    as %c ⟨%mono, %s0, %τ', ⟨-, #Hboot, #Hτ⟩, -, -, #Hs0, %Hhm, %sec, %Hwin, -, %HS3, -⟩
  · iapply Clock.readAU_reading
    iapply Clock.readAU_true
  -- (#90 S8a, pg46) the reading's anchor: `c` a reading of this boot at `τ'` (`lease.xAnchorAt`)
  ihave #Hanc : lease.xAnchorAt (GF := GF) c (τ' : Rat) $$ [Hboot Hτ Hs0]
  · iunfold lease.xAnchorAt
    iexists mono, s0, τ'
    isplit
    · ipureintro; rfl
    isplit
    · iunfold lease.xAnchor
      iexists inferInstance, inferInstance, inferInstance
      isplit
      · iexact Hboot
      · iexact Hτ
    isplit
    · iexact Hs0
    ipureintro
    refine ⟨Hhm, fun hS3 => ?_⟩
    obtain ⟨hw, -, h0, h62⟩ := HS3 (hS3 _)
    have hne : mono ≠ W64 0 := by
      intro e; subst e; simp at h0
    exact ⟨Hwin hne hw, h0, h62.1⟩
  -- (#90 S7b, pg38) the registration at `τ'`, before the read: the committed index `ci` to read at
  imod (leaseFreshRead_register γr τ') $$ Hkv Hτ with ⟨%ci0, #Hci0, Hreg⟩
  -- (#90 R (1)) the read at the larger of the registration's index and the caller's bound
  ihave ⟨%ci, ⟨%hci0, %hc0⟩, #Hci⟩ := committedAtLeast_max γr ci0 c0 $$ Hci0 Hc0
  (try wp_auto)
  wp_apply hReqT (structFieldRef EtcdServer go!"Cfg" s) et tm as %tmo -
  · iframe #
  (try wp_auto)
  wp_apply context.wp_WithTimeout ctx cd tmo $$ [] as %cctx %γc %cancel %dl ⟨#Hcancel, #Hcctx, -⟩
  · iframe #
  (try wp_auto)
  -- `s.read.LinearizableReadNotify(cctx)`, with the read loop's slot, at the committed index `0`
  ihave #HisRead' := HisRead
  iunfold isReadNotify at HisRead'
  iunfold srvReadReader at Hrrd
  icases Hrrd with ⟨%rd, #Hrd0, Hrrd⟩
  icombine Hread Hrd0 gives %Hrdeq
  subst Hrdeq
  imod saved_pred_alloc (fun (_ : List EntryModel) => iprop(True)) DFrac.discard trivial
    with ⟨%g, #Hg⟩
  ihave #Hdep : kvDep (GF := GF) γr.kv (fun (_ : List EntryModel) => iprop(True))
      (kvStM au γr.kv) $$ []
  · iunfold kvDep; iright; ipureintro; rfl
  wp_apply HisRead' $$ %cctx %_ %ci %g %(fun (_ : List EntryModel) => iprop(True)) [Hrrd]
    as %rerr ⟨Hrrd, #Herr, -, Hok⟩
  · iframe Hdep Hg Hci; iframe Hrrd; iunfold mvcc.txnCtx; iright; iexact Hcctx
  ihave Hrrd : srvReadReader s γr $$ [Hrrd]
  · iunfold srvReadReader; iexists _; iframe Hread Hrrd
  (try wp_auto)
  wp_apply Hcancel
  (try wp_auto)
  (try imodintro)
  (try wp_auto)
  iapply HΦ
  iframe Hrrd
  isplitr
  · iright
    iexact Herr
  -- (#90 R (1)) the read's success, kept for both arms
  ihave #Hri : iprop(□ (⌜rerr = GoInterface.nil⌝ -∗ readIndexOk γr ci)) $$ [Hok]
  · by_cases hn : rerr = GoInterface.nil
    · ihave ⟨#Hri, -⟩ := Hok $$ %hn
      iintro !> %_
      iexact Hri
    · iintro !> %h
      exact absurd h hn
  isplitl [Hreg]
  -- (#90 S7b, pg38) the registration, its claims' prefixes applied on a nil error
  · iintro %hrev
    ihave ⟨%i, %S, #Hidx, Hrd⟩ := Hreg $$ %hrev
    iexists (τ' : Rat), i, S
    iframe Hidx Hanc
    iintro %hnil
    iapply Hrd
    iapply readIndexOk_le γr ci0 ci hci0
    iapply Hri $$ %hnil
  -- (#90 R (1)) the caller's bound applied on a nil error
  · iintro %hnil
    iapply readIndexOk_applied γr c0
    iapply readIndexOk_le γr c0 ci hc0
    iapply Hri $$ %hnil

end proof

end EtcdGrove
end Perennial
