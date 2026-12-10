/-
Lean-first (no Rocq counterpart).

# The cluster's allocation with the clock tie's mirror (#90, P3)

Coordinator-E's ruling (#84 7577991271, option (a)): the start allocates the KV names' clock name with its mirror
(`ClockTie.lean`, `clockMirror_alloc`) and the cluster at it (`etcdstart.clusterAllocNC`'s `clk`), so the cluster's KV
names carry the mirror invariant `clockTieInv γk` that the cache's specs take (`CacheOp.spec`, `Node.specSvc`).
`clusterAllocN_tie` is `clusterAllocN` with that invariant beside the cluster's facts (`clusterFacts` itself names no
clock: the server's sections have no clock extension).

Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ClockTie
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 etcdstart

section allocG
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **`clusterAllocN` with the clock tie's mirror** (see the file header). -/
theorem clusterAllocN_tie (ids ps : List w64) (hperm : ps.Perm ids) (id0 : w64) (hid0 : id0 ∈ ids)
    (ctxs : List (List w8)) (boot : List LogEntry) (Hbc : BootCore ps ctxs boot)
    (Hrb : receiptBound GF ≤ 2 ^ 64 - 2) (Hrb2 : receiptBound GF + boot.length ≤ 2 ^ 61)
    (lm : lease.Mode) (hap : lm = .revocable → leaseIdsApart ids)
    (cret : Nat := 0) (on : Bool := false)
    (Hon : on = true → cret = 0 := by exact fun h => nomatch h) :
    ⊢ |={⊤}=> ∃ (γ : SrvRaft) (γk : KVNames) (issued cnt wn fs gen : GName)
        (idx : w64 → srvApi.KVSNames) (cok rev reg : w64 → GName),
      clockTieInv (Gg := Gg) γk ∗
      ⌜γ.vs = ps ∧ γ.rule = srvRule (W64 0) (LogEntry.toEntries boot 0) ∧
        γ.boot = LogEntry.toEntries boot 0 ∧
        γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
        γk.ids.issued = issued ∧ γk.ids.wn = wn ∧ γk.ids.fs = fs ∧ γk.ids.gen = gen ∧
        γk.cret = cret ∧ γk.lm = lm ∧ kvPfxOk γk ∧ ¬ clusterNoSnap γ.cl ∧
        (∀ id ∈ ids, lm = .revocable → idPfxOf (W16 (uint.Z id)) ∈ γk.gps) ∧
        γk.au = on⌝ ∗
      clusterFacts (GF := GF) γ γk issued cnt wn fs gen on ∗
      ([∗list] id ∈ ids, memberSlice (GF := GF) γ ps ctxs (LogEntry.toEntries boot 0) cnt wn fs gen
        (xsOf ids idx (idPfxOf (W16 (uint.Z id)))) (idx id) (cok id) (rev id) (reg id) id) ∗
      (if on then
        iprop(⌜γk.rlog = γ.log⌝ ∗
          etcdKV γk (kvStateOf (kvModel γk (bootEntries (LogEntry.toEntries boot 0)))) ∗
          authHistView γk [srvAuthSt0])
      else etcdKV γk (kvModelSt γk (bootEntries (LogEntry.toEntries boot 0)))) := by
  istart
  imod (clockMirror_alloc (Gg := Gg) ⊤) with ⟨%c, #Hm⟩
  imod (clusterAllocNC (GF := GF) ids ps hperm id0 hid0 ctxs boot Hbc Hrb Hrb2 lm hap cret on Hon c)
    with ⟨%γ, %γk, %issued, %cnt, %wn, %fs, %gen, %idx, %cok, %rev, %reg, %hclk, H⟩
  imodintro
  iexists γ, γk, issued, cnt, wn, fs, gen, idx, cok, rev, reg
  iframe H
  unfold clockTieInv
  rw [hclk]
  iexact Hm

end allocG

end leasetiming
end EtcdGrove
end Perennial
